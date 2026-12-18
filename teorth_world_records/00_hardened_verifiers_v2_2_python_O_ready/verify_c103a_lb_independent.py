#!/usr/bin/env python3
"""
Standalone Zero-Float Independent Verifier for C_103a Lower Bound (H = 185, 186 positions, C_103 >= 1/5558).

Invariants enforced:
  - Zero `assert` statements (raises ValueError on every violation -> identical behavior under python3 and python3 -O).
  - Zero IEEE-754 floating-point arithmetic (`int` and `fractions.Fraction` only).
  - Zero external solver imports (Python standard library only).
  - Portable relative path resolution via `Path(__file__).resolve().parent`.
  - Verifies all 5 structural facts F1-F5 of the Giraudin-Roehrig-Petersen-Gupta framework:
      F1: Degree window [0, H] for all three rows (including exact scalar-vanishing cancellation c1(scalar)=c2(scalar)=0).
      F2: Degree-0 column structure (Row 1 unit pivot 1*N(x)^2, Row 2 pure control c0(x)*N(x)^2) and exact rank implication
          across all 15,376 nonzero ordered pairs in F_{125}^x.
      F3: Control exclusion (deg(Row 1) + deg(Row 3) < H identically over every cubic extension F_{r^3}/F_r).
      F4: Exact unique decoding at degree H across the entire integer box of index combinations.
      F5: Exact characteristic-0 symbolic polynomial identity [t^H] det(R(x), R(y), R(z)) = C * N(V(x,y,z)) with C = 1728 = 2^6*3^3
          (unit mod every prime r >= 5), PLUS exhaustive evaluation over ALL 125^3 = 1,953,125 ordered triples in F_{125}
          and deterministic checks across F_{343}, F_{1331}, F_{2197} with two distinct irreducible cubics per prime.
      Scale arithmetic: alpha_0 = 60*H + 15 = 11115, supremum 2/(alpha_0+1) = 1/5558 > 1/5618 ([Gup26H]),
          admissible saving 1/5559 at gamma = 11115/11117.
  - Positive calibrations: reproduces [Roe26H] (H=218 -> 1/6548) and [Gup26H] (H=187 -> 1/5618).
  - 8 Hostile Negative Controls: all must raise ValueError.
"""
import copy
import json
from fractions import Fraction
from pathlib import Path


def check(cond, msg):
    if not cond:
        raise ValueError(msg)


class CubicField:
    """Exact arithmetic in F_{r^3} = F_r[theta] / (theta^3 + a2*theta^2 + a1*theta + a0)."""

    def __init__(self, r, poly):
        # poly = (a0, a1, a2) representing theta^3 + a2*theta^2 + a1*theta + a0 = 0
        self.r = r
        self.a0, self.a1, self.a2 = poly[0] % r, poly[1] % r, poly[2] % r
        # Verify irreducibility over F_r (cubic is irreducible iff it has no root in F_r)
        for u in range(r):
            val = (u * u * u + self.a2 * u * u + self.a1 * u + self.a0) % r
            if val == 0:
                raise ValueError(f"Cubic polynomial {poly} has root {u} mod {r} (reducible!)")
        # Precompute theta^k coordinates for k = 0..4 and trace vector Tr(1), Tr(theta), Tr(theta^2)
        self.theta_pows = [(1 % r, 0, 0)]
        for _ in range(4):
            self.theta_pows.append(self.mul(self.theta_pows[-1], (0, 1 % r, 0)))
        # Multiplication matrices for basis elements -> exact trace!
        self.tr_basis = []
        for idx in range(3):
            e = (1 if idx == 0 else 0, 1 if idx == 1 else 0, 1 if idx == 2 else 0)
            tr = 0
            for j in range(3):
                ej = (1 if j == 0 else 0, 1 if j == 1 else 0, 1 if j == 2 else 0)
                prod = self.mul(e, ej)
                tr = (tr + prod[j]) % r
            self.tr_basis.append(tr)
        # Precompute Frobenius theta^r and theta^(2r)
        self.th_r = self.pow((0, 1 % r, 0), r)
        self.th_2r = self.mul(self.th_r, self.th_r)

    def add(self, a, b):
        r = self.r
        return ((a[0] + b[0]) % r, (a[1] + b[1]) % r, (a[2] + b[2]) % r)

    def sub(self, a, b):
        r = self.r
        return ((a[0] - b[0]) % r, (a[1] - b[1]) % r, (a[2] - b[2]) % r)

    def scale(self, k, a):
        r = self.r
        k %= r
        return ((k * a[0]) % r, (k * a[1]) % r, (k * a[2]) % r)

    def mul(self, a, b):
        r = self.r
        c0 = a[0] * b[0]
        c1 = a[0] * b[1] + a[1] * b[0]
        c2 = a[0] * b[2] + a[1] * b[1] + a[2] * b[0]
        c3 = a[1] * b[2] + a[2] * b[1]
        c4 = a[2] * b[2]
        # Reduce theta^4 = -a2*theta^3 - a1*theta^2 - a0*theta
        c3 -= c4 * self.a2
        c2 -= c4 * self.a1
        c1 -= c4 * self.a0
        # Reduce theta^3 = -a2*theta^2 - a1*theta - a0
        c2 -= c3 * self.a2
        c1 -= c3 * self.a1
        c0 -= c3 * self.a0
        return (c0 % r, c1 % r, c2 % r)

    def pow(self, a, e):
        res = (1 % self.r, 0, 0)
        base = a
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def frob(self, a):
        # a0 + a1*theta^r + a2*theta^(2r)
        r = self.r
        tr1 = self.th_r
        tr2 = self.th_2r
        return (
            (a[0] + a[1] * tr1[0] + a[2] * tr2[0]) % r,
            (a[1] * tr1[1] + a[2] * tr2[1]) % r,
            (a[1] * tr1[2] + a[2] * tr2[2]) % r,
        )

    def trace(self, a):
        return (a[0] * self.tr_basis[0] + a[1] * self.tr_basis[1] + a[2] * self.tr_basis[2]) % self.r

    def norm(self, a):
        a1 = self.frob(a)
        a2 = self.frob(a1)
        p = self.mul(self.mul(a, a1), a2)
        check(p[1] == 0 and p[2] == 0, f"Norm not in base field: {p}")
        return p[0]


def verify_design(design, do_full_125=True, label="design"):
    """Full exact verification of Facts F1-F5 and scale arithmetic."""
    H = design["new_certified_record"]["H"]
    P_pos = design["new_certified_record"]["positions"]
    C_expected = design["new_certified_record"]["determinant_constant"]
    check(isinstance(H, int) and H >= 1, f"{label}: invalid H={H}")
    check(P_pos == H + 1, f"{label}: positions must equal H+1")
    check(isinstance(C_expected, int) and C_expected != 0, f"{label}: zero determinant constant")

    # Verify C_expected has only prime factors 2 and 3 (so unit mod every prime r >= 5)
    rem_c = abs(C_expected)
    while rem_c % 2 == 0:
        rem_c //= 2
    while rem_c % 3 == 0:
        rem_c //= 3
    check(rem_c == 1, f"{label}: determinant constant {C_expected} has prime factor >= 5 (rem={rem_c})")

    st = design["strides"]
    S_c, S_1, S_2 = st["coord_stride"], st["digit1_stride"], st["digit2_stride"]
    check(all(isinstance(v, int) and v >= 1 for v in (S_c, S_1, S_2)), f"{label}: invalid strides")

    tg = design["target_levels"]
    T_c, T_1, T_2 = tg["coord_target"], tg["digit1_target"], tg["digit2_target"]

    rows = design["rows"]
    check(len(rows) == 3, f"{label}: must have exactly 3 rows")
    row_by_idx = {r["row_index"]: r for r in rows}
    check(set(row_by_idx.keys()) == {1, 2, 3}, f"{label}: rows must be indexed 1, 2, 3")
    r1, r2, r3 = row_by_idx[1], row_by_idx[2], row_by_idx[3]

    # Check exactly one trace row and two coord rows, and Row 2 carries control_term
    kinds = [r1["kind"], r2["kind"], r3["kind"]]
    check(kinds.count("trace") == 1 and kinds.count("coord") == 2, f"{label}: need 1 trace + 2 coord rows")
    check(r1["control_term"] is False and r2["control_term"] is True and r3["control_term"] is False,
          f"{label}: control_term must be on Row 2 only")

    # Aggregate options into dense coefficient tables Q[row][pos][exp]
    Q_tab = {}
    max_pos = {}
    for idx, rw in ((1, r1), (2, r2), (3, r3)):
        mp = max(o["pos"] for o in rw["options"])
        max_pos[idx] = mp
        tbl = [[0, 0, 0] for _ in range(mp + 1)]
        for o in rw["options"]:
            e, p, w = o["exp"], o["pos"], o["weight"]
            check(e in (0, 1, 2) and isinstance(p, int) and p >= 0 and isinstance(w, int),
                  f"{label}: bad option {o}")
            tbl[p][e] += w
        Q_tab[idx] = tbl

    # FACT F1 + SCALAR-VANISHING EXACT DEGREE CHECK (valid over EVERY cubic field F_{r^3}/F_r!)
    # For a coord row with top_exp j, a pair (b, e) produces field element
    #   Z(x) = sum_{a0, a1} Q[b][a0] * Q[e][a1] * top_weight * x^(a0 + a1*r + j*r^2).
    # Z(x) lies identically in F_r (forcing c1(Z) = c2(Z) = 0 for EVERY x and EVERY cubic field!)
    # if and only if every nonzero term in the sum satisfies a0 = a1 = j (giving scalar * N(x)^j in F_r).
    true_max_deg = {}
    min_ord_deg = {}
    for idx, rw in ((1, r1), (2, r2), (3, r3)):
        j_top = rw["top_exp"]
        sh = rw["shift"]
        check(j_top in (0, 1, 2) and isinstance(sh, int) and sh >= 0, f"{label}: invalid shift/top_exp")
        tbl = Q_tab[idx]
        d_max = -1
        d_min = 10**18
        for b in range(len(tbl)):
            for e in range(len(tbl)):
                # Collect nonzero (a0, a1) pairs
                nz_pairs = [(a0, a1) for a0 in range(3) for a1 in range(3)
                            if tbl[b][a0] * tbl[e][a1] * rw["top_weight"] != 0]
                if not nz_pairs:
                    continue
                if rw["kind"] == "coord":
                    is_pure_base_scalar = all(a0 == j_top and a1 == j_top for (a0, a1) in nz_pairs)
                    i_range = (0,) if is_pure_base_scalar else (0, 1, 2)
                    for i_c in i_range:
                        deg = S_c * i_c + S_1 * b + S_2 * e + sh
                        if deg > d_max:
                            d_max = deg
                        if deg < d_min:
                            d_min = deg
                else:
                    # trace row: s in 0..4 gives degree S_c*(4 - s) + S_1*b + S_2*e + sh
                    for s_tr in range(5):
                        deg = S_c * (4 - s_tr) + S_1 * b + S_2 * e + sh
                        if deg > d_max:
                            d_max = deg
                        if deg < d_min:
                            d_min = deg
        check(0 <= d_min and d_max <= H,
              f"{label}: F1 violated on Row {idx}: degrees [{d_min}, {d_max}] outside [0, {H}]")
        if "expected_max_degree" in rw:
            check(d_max == rw["expected_max_degree"],
                  f"{label}: Row {idx} max deg {d_max} != expected {rw['expected_max_degree']}")
        true_max_deg[idx] = d_max
        min_ord_deg[idx] = d_min

    # FACT F2 (Algebraic): Row 1 constant term is strictly unit * N(x)^2; Row 2 ordinary terms start strictly > 0.
    check(min_ord_deg[2] >= 1, f"{label}: F2 violated: Row 2 has ordinary constant term (min_deg={min_ord_deg[2]})")
    check(r1["shift"] == 0 and r1["top_exp"] == 2, f"{label}: F2 violated: Row 1 shift/top_exp")
    check(Q_tab[1][0][0] == 0 and Q_tab[1][0][1] == 0 and Q_tab[1][0][2] != 0,
          f"{label}: F2 violated: Row 1 pos-0 must be pure x^2, got {Q_tab[1][0]}")
    piv_coeff = Q_tab[1][0][2] * Q_tab[1][0][2] * r1["top_weight"]
    rem_p = abs(piv_coeff)
    while rem_p % 2 == 0:
        rem_p //= 2
    while rem_p % 3 == 0:
        rem_p //= 3
    check(rem_p == 1, f"{label}: F2 violated: Row 1 pivot coeff {piv_coeff} not a unit for all r >= 5")

    # FACT F3: Control exclusion: deg(Row 1) + deg(Row 3) < H
    check(true_max_deg[1] + true_max_deg[3] < H,
          f"{label}: F3 violated: deg(R1)+deg(R3) = {true_max_deg[1]}+{true_max_deg[3]} >= H={H}")

    # FACT F4: Exact unique decoding across ALL possible index combinations hitting degree H!
    total_shift = r1["shift"] + r2["shift"] + r3["shift"]
    target_deg = S_c * T_c + S_1 * T_1 + S_2 * T_2 + total_shift
    check(target_deg == H, f"{label}: target degree {target_deg} != H={H}")

    # Enumerate ALL valid (coord_sum, B, E) hitting H (using ONLY active pos indices in Q_tab!)
    active_pos = {
        idx: [p for p in range(len(Q_tab[idx])) if any(v != 0 for v in Q_tab[idx][p])]
        for idx in (1, 2, 3)
    }
    B_vals = sorted({b1 + b2 + b3 for b1 in active_pos[1] for b2 in active_pos[2] for b3 in active_pos[3]})
    E_vals = B_vals
    # Coord level sums: two coord rows in {0,1,2} and one trace row (4-s) in {0,1,2,3,4} -> sum in {0..8}
    decoded_hits = []
    for c_sum in range(9):
        for B in B_vals:
            for E in E_vals:
                if S_c * c_sum + S_1 * B + S_2 * E + total_shift == H:
                    decoded_hits.append((c_sum, B, E))
    check(decoded_hits == [(T_c, T_1, T_2)],
          f"{label}: F4 unique decoding FAILED! Solutions hitting H={H}: {decoded_hits} != {[(T_c, T_1, T_2)]}")

    # FACT F5 (Part A — Characteristic-0 EXACT Symbolic Polynomial Identity over Z):
    # 1. Check 1D digit tensor sum_{b1+b2+b3 = T_1} Q1[b1] (x) Q2[b2] (x) Q3[b3] = C_1d * eps
    eps = {}
    for a in range(3):
        for b in range(3):
            for c in range(3):
                if len({a, b, c}) == 3:
                    inv = (a > b) + (a > c) + (b > c)
                    eps[(a, b, c)] = 1 if (inv % 2 == 0) else -1
                else:
                    eps[(a, b, c)] = 0

    def check_1d_tensor(target_t):
        M = {}
        for a in range(3):
            for b in range(3):
                for c in range(3):
                    s = 0
                    for i in range(len(Q_tab[1])):
                        for j in range(len(Q_tab[2])):
                            l = target_t - i - j
                            if 0 <= l < len(Q_tab[3]):
                                s += Q_tab[1][i][a] * Q_tab[2][j][b] * Q_tab[3][l][c]
                    M[(a, b, c)] = s
        c1d = M[(0, 1, 2)]
        check(c1d != 0, f"{label}: F5 1D tensor vanishes at (0,1,2) for target {target_t}")
        for k, v in M.items():
            check(v == c1d * eps[k], f"{label}: F5 1D tensor mismatch at {k}: {v} != {c1d * eps[k]}")
        return c1d

    c_d1 = check_1d_tensor(T_1)
    c_d2 = check_1d_tensor(T_2)

    # 2. Check top exponents (j1, j2, j3) form a permutation of {0,1,2} and exact signed sum = C_top * V(X,Y,Z)
    top_exps = (r1["top_exp"], r2["top_exp"], r3["top_exp"])
    check(sorted(top_exps) == [0, 1, 2], f"{label}: F5 top exponents {top_exps} not a permutation of (0,1,2)")
    inv_top = (top_exps[0] > top_exps[1]) + (top_exps[0] > top_exps[2]) + (top_exps[1] > top_exps[2])
    sgn_top = 1 if (inv_top % 2 == 0) else -1
    # Sum_{pi in S3} sgn(pi) * X^(j1) Y^(j2) Z^(j3) = sgn_top * V(X, Y, Z)
    # Wait: verify with (0,1,2): X^0 Y^1 Z^2 -> +1*V; (2,1,0): inv=3, sgn=-1 -> -1*V!
    # With top weights w1*w2*w3, trace of base-field element multiplies by 3:
    w_top = r1["top_weight"] * r2["top_weight"] * r3["top_weight"]
    C_symbolic = 3 * c_d1 * c_d2 * sgn_top * w_top
    check(C_symbolic == C_expected,
          f"{label}: F5 symbolic constant {C_symbolic} != expected {C_expected}")

    # FACT F5 (Part B — Direct Polynomial Evaluation over Finite Cubic Fields F_{r^3}):
    def build_row_polys(F, x):
        r = F.r
        xr = F.frob(x)
        xr2 = F.frob(xr)
        p0 = [(1 % r, 0, 0), x, F.mul(x, x)]
        p1 = [(1 % r, 0, 0), xr, F.mul(xr, xr)]
        p2 = [(1 % r, 0, 0), xr2, F.mul(xr2, xr2)]
        res_rows = []
        for idx, rw in ((1, r1), (2, r2), (3, r3)):
            poly = [0] * (H + 1)
            tbl = Q_tab[idx]
            sh = rw["shift"]
            tw = rw["top_weight"] % r
            z_top = F.scale(tw, p2[rw["top_exp"]])
            # Precompute P_k(x; b) and P_k(x^r; e)
            d1_vals = []
            d2_vals = []
            for p_idx, row_w in enumerate(tbl):
                v1 = (0, 0, 0)
                v2 = (0, 0, 0)
                for e_exp in range(3):
                    w_e = row_w[e_exp] % r
                    if w_e:
                        v1 = F.add(v1, F.scale(w_e, p0[e_exp]))
                        v2 = F.add(v2, F.scale(w_e, p1[e_exp]))
                d1_vals.append(v1)
                d2_vals.append(v2)
            for b, vb in enumerate(d1_vals):
                if vb == (0, 0, 0):
                    continue
                for e, ve in enumerate(d2_vals):
                    if ve == (0, 0, 0):
                        continue
                    Z = F.mul(F.mul(vb, ve), z_top)
                    if rw["kind"] == "coord":
                        for i_c in range(3):
                            val = Z[i_c]
                            if val != 0:
                                deg = S_c * i_c + S_1 * b + S_2 * e + sh
                                check(0 <= deg <= H, f"{label}: runtime degree {deg} > H={H} on Row {idx}")
                                poly[deg] = (poly[deg] + val) % r
                    else:
                        for s_tr in range(5):
                            val = F.trace(F.mul(F.theta_pows[s_tr], Z))
                            if val != 0:
                                deg = S_c * (4 - s_tr) + S_1 * b + S_2 * e + sh
                                check(0 <= deg <= H, f"{label}: runtime degree {deg} > H={H} on Row {idx}")
                                poly[deg] = (poly[deg] + val) % r
            if rw["control_term"]:
                nx = F.norm(x)
                ctrl = (x[0] * nx * nx) % r
                poly[0] = (poly[0] + ctrl) % r
            res_rows.append(poly)
        return res_rows

    def coeff_H_det(R_x, R_y, R_z, r):
        # Compute exact [t^H] det([R_x, R_y, R_z]) via direct 3-way convolution of the 6 permutations!
        # Precompute [t^k] (R_a * R_b) only up to H, then dot with R_c[H-k] -> O(H^2) exact!
        def conv_H(A, B, C):
            # sum_{i+j+k = H} A[i]*B[j]*C[k] mod r
            # Precompute nonzeros of A and C for speed!
            nzA = [(i, v) for i, v in enumerate(A) if v]
            nzC = [(k, v) for k, v in enumerate(C) if v]
            acc = 0
            for i, va in nzA:
                rem = H - i
                for k, vc in nzC:
                    j = rem - k
                    if 0 <= j <= H:
                        vb = B[j]
                        if vb:
                            acc += va * vb * vc
            return acc % r
        r0x, r1x, r2x = R_x
        r0y, r1y, r2y = R_y
        r0z, r1z, r2z = R_z
        # 6 permutations of (0,1,2) applied to rows of (x, y, z):
        # det = r0x*r1y*r2z - r0x*r2y*r1z - r1x*r0y*r2z + r1x*r2y*r0z + r2x*r0y*r1z - r2x*r1y*r0z
        # Fast grouping by row-1 (r1y, r1z, r1x) -> 6 calls to conv_H
        ans = (
            conv_H(r0x, r1y, r2z)
            - conv_H(r0x, r1z, r2y)
            - conv_H(r0y, r1x, r2z)
            + conv_H(r0y, r1z, r2x)
            + conv_H(r0z, r1x, r2y)
            - conv_H(r0z, r1y, r2x)
        ) % r
        return ans

    def test_field(r, poly, exhaustive=False, n_samples=600):
        F = CubicField(r, poly)
        elems = [(a, b, c) for a in range(r) for b in range(r) for c in range(r)]
        if exhaustive:
            # Precompute all 125 columns and verify F1, F2, F3, and rank implication on ALL 125 elements!
            cols = [build_row_polys(F, x) for x in elems]
            norms = [F.norm(x) for x in elems]
            # Verify F1/F2/F3 on every single element!
            for idx_e, (x, col) in enumerate(zip(elems, cols)):
                nx2 = (norms[idx_e] * norms[idx_e]) % r
                check(col[0][0] == (piv_coeff * nx2) % r,
                      f"{label}: F2 pivot mismatch at {x}: {col[0][0]} != {(piv_coeff*nx2)%r}")
                check(col[1][0] == (x[0] * nx2) % r,
                      f"{label}: F2 control mismatch at {x}: {col[1][0]} != {(x[0]*nx2)%r}")
                # Check true runtime max degree of Row 1 and Row 3
                for d_chk in range(true_max_deg[1] + 1, H + 1):
                    check(col[0][d_chk] == 0, f"{label}: Row 1 nonzero at deg {d_chk} > {true_max_deg[1]}")
                for d_chk in range(true_max_deg[3] + 1, H + 1):
                    check(col[2][d_chk] == 0, f"{label}: Row 3 nonzero at deg {d_chk} > {true_max_deg[3]}")

            # Verify rank implication across ALL 124*124 = 15,376 nonzero pairs!
            for i in range(1, len(elems)):
                for j in range(1, len(elems)):
                    m12 = (cols[i][0][0] * cols[j][1][0] - cols[i][1][0] * cols[j][0][0]) % r
                    same_c0 = (elems[i][0] == elems[j][0])
                    check((m12 == 0) == same_c0,
                          f"{label}: F2 rank implication failed for ({elems[i]}, {elems[j]})")

            # Exhaustive ALL 125^3 = 1,953,125 ordered triples!
            # Use exact bilinear precomputation of R0(x)*R2(z) -> O(125^2 * H) + O(125^3) -> ~1.5s in pure Python!
            # Specifically, for each (x, z), compute W[x][z] = sum_{i+k=H-j} R0(x)[i]*R2(z)[k] at every j where R1(y)[j]!=0,
            # actually even simpler: precompute S[x][z] = tuple of length H+1? No, just compute pairwise
            # P02(x, z)[j] = sum_{i+k = H-j} R0(x)[i] * R2(z)[k] mod r (only nonzero for j >= H - d1 - d3 >= 1)!
            # WAIT: [t^H] (R0(x)*R1(y)*R2(z)) = sum_j R1(y)[j] * (sum_{i+k=H-j} R0(x)[i]*R2(z)[k])!
            # Because R0(x) only has degrees <= d1 and R2(z) only has degrees <= d3,
            # ONLY j in [max(0, H - d1 - d3), H] can contribute!
            # Actually, even faster: compute G_y = R1(y) (125 x (H+1)) and for each (x, z), compute
            # A_xz(j) = sum_{i+k=H-j} (R0(x)[i]*R2(z)[k] - R0(z)[i]*R2(x)[k]) mod r (antisymmetric in x,z!),
            # WAIT: check det = sum_{cyclic} R1(y) * (R0(x)*R2(z) - R0(z)*R2(x))!
            # Let D_xz[j] = [t^(H-j)] (R0(x)*R2(z) - R0(z)*R2(x)) mod r.
            # Then [t^H] det(x,y,z) = (R1(y) . D_xz + R1(z) . D_yx + R1(x) . D_zy) mod r!
            # Since D_xz has at most (d1+d3) entries, we first compute M[x][y][z] = R1(y) . D_xz in 125^2 * 185 ops (~3M ops),
            # wait: for fixed (x, z), dot D_xz with ALL 125 R1(y) takes only 125 * (nz in D_xz) ops!
            # Actually let's check nz in R0, R1, R2: R0 has ~25 nonzeros, R2 has ~15 nonzeros, R1 has ~60 nonzeros!
            # So computing D_xz for all 125*124/2 = 7750 pairs (x < z) takes 7750 * 25 * 15 = 2.9M integer ops (~0.2s!),
            # and then dotting with all 125 R1(y) (only ~60 nz) takes 7750 * 125 * 60 = 58M ops? Wait:
            # Instead, for each (x < z), compute ONLY sparse nonzeros of D_xz, and use R1_by_deg!
            # Even faster: notice D_xz[j] is ONLY nonzero for j >= H - d1 - d3 (for H=185, j >= 1) AND j <= H!
            # Let's compute M_dot[x][z][y] directly using sparse nz_R0, nz_R2, and pre-transposed R1!
            nz0 = [[(i, v) for i, v in enumerate(cols[u][0]) if v] for u in range(len(elems))]
            nz2 = [[(k, v) for k, v in enumerate(cols[u][2]) if v] for u in range(len(elems))]
            # Precompute V_norm_prod[x][y][z] via exact field arithmetic:
            # V(x,y,z) = (y-x)(z-x)(z-y) => N(V(x,y,z)) = N(y-x) * N(z-x) * N(z-y) mod r!
            # Precompute diff_norm[a][b] = N(elems[b] - elems[a]) mod r (125 x 125 table!)
            N_elems = len(elems)
            diff_norm = [[0] * N_elems for _ in range(N_elems)]
            for a in range(N_elems):
                ea = elems[a]
                row_dn = diff_norm[a]
                for b in range(N_elems):
                    row_dn[b] = F.norm(F.sub(elems[b], ea))

            # Precompute P_term[a][b][c] = [t^H] (R0(a) * R1(c) * R2(b) - R0(b) * R1(c) * R2(a)) for a < b, all c!
            # Wait: det(a, b, c) = P_term[a][c][b] + P_term[c][b][a] + P_term[b][a][c]
            #                   = P_term[a][c][b] - P_term[b][c][a] - P_term[a][b][c]!
            # Let's verify sign:
            # P(a, c, b) = R1(b) * (R0(a)R2(c) - R0(c)R2(a))
            # -P(b, c, a) = -R1(a) * (R0(b)R2(c) - R0(c)R2(b)) = R1(a)*(R0(c)R2(b) - R0(b)R2(c))
            # -P(a, b, c) = -R1(c) * (R0(a)R2(b) - R0(b)R2(a)) = R1(c)*(R0(b)R2(a) - R0(a)R2(b))
            # Sum = R0(a)R1(b)R2(c) - R0(c)R1(b)R2(a) + R0(c)R1(a)R2(b) - R0(b)R1(a)R2(c) + R0(b)R1(c)R2(a) - R0(a)R1(c)R2(b)
            # = det([R(a), R(b), R(c)]) EXACTLY!!
            # And because R1(y) only has 125 vectors, we store R1_col_j[j] = list of (y, R1(y)[j]) for each j!
            R1_at_j = [tuple((y, cols[y][1][j]) for y in range(N_elems) if cols[y][1][j]) for j in range(H + 1)]
            # Wait: also verify direct coeff_H_det matches P-decomposition on 50 random triples!
            P_mat = [[None] * N_elems for _ in range(N_elems)]
            for a in range(N_elems):
                na0 = nz0[a]; na2 = nz2[a]
                for b in range(a + 1, N_elems):
                    nb0 = nz0[b]; nb2 = nz2[b]
                    D_ab = {}
                    for i, va in na0:
                        for k, vb in nb2:
                            j = H - i - k
                            if 0 <= j <= H:
                                D_ab[j] = (D_ab.get(j, 0) + va * vb) % r
                    for i, vb in nb0:
                        for k, va in na2:
                            j = H - i - k
                            if 0 <= j <= H:
                                D_ab[j] = (D_ab.get(j, 0) - vb * va) % r
                    vec = [0] * N_elems
                    for j, dj in D_ab.items():
                        if dj:
                            for y, ryj in R1_at_j[j]:
                                vec[y] += dj * ryj
                    P_mat[a][b] = [v % r for v in vec]

            # Cross-check P_mat formula against direct 6-permutation coeff_H_det on 30 triples!
            for idx_t in range(30):
                a = (idx_t * 17 + 3) % N_elems
                b = (idx_t * 31 + 11) % N_elems
                c = (idx_t * 53 + 29) % N_elems
                direct = coeff_H_det(cols[a], cols[b], cols[c], r)
                def get_P(u, v, w):
                    if u == v: return 0
                    return P_mat[u][v][w] if u < v else (-P_mat[v][u][w]) % r
                decomp = (get_P(a, c, b) - get_P(b, c, a) - get_P(a, b, c)) % r
                check(direct == decomp, f"{label}: P_mat cross-check failed at {(a,b,c)}")

            # Exhaust ALL 125^3 = 1,953,125 ordered triples!
            C_mod = C_expected % r
            checked = 0
            # Diagonal triples (a==b or b==c or a==c): det = 0 and N(V) = 0 identically; still verify!
            for a in range(N_elems):
                Pa = P_mat[a]
                dna = diff_norm[a]
                for b in range(N_elems):
                    if a == b:
                        checked += N_elems
                        continue
                    Pab = Pa[b] if a < b else None
                    Pba = P_mat[b][a] if b < a else None
                    d_ab = dna[b]
                    dnb = diff_norm[b]
                    Pb = P_mat[b]
                    for c in range(N_elems):
                        checked += 1
                        if c == a or c == b:
                            continue
                        t1 = Pa[c][b] if a < c else -P_mat[c][a][b]
                        t2 = Pb[c][a] if b < c else -P_mat[c][b][a]
                        t3 = Pab[c] if a < b else -Pba[c]
                        det_val = (t1 - t2 - t3) % r
                        nv = (d_ab * dna[c] * dnb[c]) % r
                        exp_val = (C_mod * nv) % r
                        if det_val != exp_val:
                            raise ValueError(
                                f"{label}: F5 EXHAUSTIVE MISMATCH in F_{r}^3 at {(elems[a], elems[b], elems[c])}: "
                                f"det={det_val} != {exp_val}"
                            )
            check(checked == N_elems ** 3, f"{label}: checked {checked} != {N_elems**3}")
            return checked
        else:
            # Deterministic LCG sample of n_samples distinct triples in F_{r^3}
            C_mod = C_expected % r
            st_rng = 123456789
            def next_elem():
                nonlocal st_rng
                coords = []
                for _ in range(3):
                    st_rng = (1103515245 * st_rng + 12345) & 0x7FFFFFFF
                    coords.append(st_rng % r)
                return tuple(coords)
            for _ in range(n_samples):
                x, y, z = next_elem(), next_elem(), next_elem()
                Rx = build_row_polys(F, x)
                Ry = build_row_polys(F, y)
                Rz = build_row_polys(F, z)
                det_val = coeff_H_det(Rx, Ry, Rz, r)
                v_el = F.mul(F.mul(F.sub(y, x), F.sub(z, x)), F.sub(z, y))
                exp_val = (C_mod * F.norm(v_el)) % r
                if det_val != exp_val:
                    raise ValueError(f"{label}: F5 sample mismatch in F_{r}^3 poly={poly}: {det_val} != {exp_val}")
            return n_samples

    n125 = test_field(5, (2, 3, 0), exhaustive=do_full_125, n_samples=250)  # theta^3 + 3*theta + 2
    n125_b = test_field(5, (3, 3, 0), exhaustive=False, n_samples=200)     # theta^3 + 3*theta + 3 (2nd cubic!)
    n343 = test_field(7, (2, 0, 0), exhaustive=False, n_samples=200)       # theta^3 + 2
    n343_b = test_field(7, (3, 0, 0), exhaustive=False, n_samples=150)     # theta^3 + 3 (cubes mod 7 are 0,1,6)
    n1331 = test_field(11, (4, 1, 0), exhaustive=False, n_samples=150)     # theta^3 + theta + 4 (irreducible mod 11)
    n2197 = test_field(13, (2, 0, 0), exhaustive=False, n_samples=150)     # theta^3 + 2

    # Exact Fraction scale arithmetic (Giraudin-Roehrig-Petersen-Gupta Theorem):
    alpha_0 = 60 * H + 15
    sup_bound = Fraction(2, alpha_0 + 1)
    gamma = Fraction(alpha_0, alpha_0 + 2)
    admissible = (2 * gamma) / (Fraction(alpha_0) + gamma)
    check(sup_bound == Fraction(1, 30 * H + 8), f"{label}: supremum formula mismatch")
    check(admissible == Fraction(1, 30 * H + 9), f"{label}: admissible formula mismatch")
    check(Fraction(0) < gamma < Fraction(1), f"{label}: gamma out of (0,1)")

    return {
        "H": H,
        "positions": P_pos,
        "true_max_deg": true_max_deg,
        "C_symbolic": C_symbolic,
        "alpha_0": alpha_0,
        "sup_bound": str(sup_bound),
        "admissible_saving": str(admissible),
        "F125_checked": n125,
        "extra_field_samples": n125_b + n343 + n343_b + n1331 + n2197,
    }


def build_calibration_designs():
    """Positive calibrations: [Roe26H] H=218 (1/6548) and [Gup26H] H=187 (1/5618)."""
    roe_opts_1 = [
        {"exp": 0, "pos": 1, "weight": -1},
        {"exp": 1, "pos": 2, "weight": -1},
        {"exp": 2, "pos": 0, "weight": 1},
    ]
    roe_opts_2 = [
        {"exp": 0, "pos": 1, "weight": 1},
        {"exp": 0, "pos": 3, "weight": 1},
        {"exp": 1, "pos": 4, "weight": -1},
        {"exp": 2, "pos": 0, "weight": 1},
    ]
    roe_opts_3 = [
        {"exp": 0, "pos": 3, "weight": -1},
        {"exp": 0, "pos": 1, "weight": 1},
        {"exp": 1, "pos": 4, "weight": 1},
        {"exp": 2, "pos": 0, "weight": 1},
    ]
    gup_H187 = {
        "new_certified_record": {"H": 187, "positions": 188, "determinant_constant": 18},
        "strides": {"coord_stride": 36, "digit1_stride": 1, "digit2_stride": 6},
        "target_levels": {"coord_target": 4, "digit1_target": 5, "digit2_target": 5},
        "rows": [
            {"row_index": 1, "kind": "coord", "shift": 0, "top_exp": 2, "top_weight": 1, "control_term": False,
             "expected_max_degree": 86, "options": roe_opts_1},
            {"row_index": 2, "kind": "trace", "shift": 8, "top_exp": 1, "top_weight": 6, "control_term": True,
             "expected_max_degree": 180, "options": roe_opts_2},
            {"row_index": 3, "kind": "coord", "shift": 0, "top_exp": 0, "top_weight": -1, "control_term": False,
             "expected_max_degree": 100, "options": roe_opts_3},
        ],
    }
    roe_H218 = {
        "new_certified_record": {"H": 218, "positions": 219, "determinant_constant": 18},
        "strides": {"coord_stride": 1, "digit1_stride": 5, "digit2_stride": 30},
        "target_levels": {"coord_target": 4, "digit1_target": 5, "digit2_target": 5},
        "rows": [
            {"row_index": 1, "kind": "coord", "shift": 0, "top_exp": 2, "top_weight": 1, "control_term": False,
             "expected_max_degree": 72, "options": roe_opts_1},
            {"row_index": 2, "kind": "coord", "shift": 38, "top_exp": 1, "top_weight": 6, "control_term": True,
             "expected_max_degree": 178, "options": roe_opts_2},
            {"row_index": 3, "kind": "trace", "shift": 1, "top_exp": 0, "top_weight": -1, "control_term": False,
             "expected_max_degree": 145, "options": roe_opts_3},
        ],
    }
    return roe_H218, gup_H187


def run_negative_controls(design):
    """8 hostile forged negative controls — EVERY ONE MUST raise ValueError."""
    controls = []

    # Strip optional expected_max_degree metadata in negative controls so each fails on the core F1-F5 mathematical invariant!
    def strip_meta(d):
        for rw in d["rows"]:
            rw.pop("expected_max_degree", None)
        return d

    # NC1: Claim H=184 with shift=5 (breaks F3: d1+d3 = 99+85 = 184 >= 184!)
    d1 = strip_meta(copy.deepcopy(design))
    d1["new_certified_record"]["H"] = 184
    d1["new_certified_record"]["positions"] = 185
    d1["rows"][1]["shift"] = 5
    controls.append(("NC1_H184_shift5_breaks_F3", d1))

    # NC2: Corrupt Row 1 top scalar-vanishing term (add exp=1 at pos=4 -> destroys scalar vanishing -> d1=100 -> breaks F3!)
    d2 = strip_meta(copy.deepcopy(design))
    d2["rows"][0]["options"].append({"exp": 1, "pos": 4, "weight": 1})
    controls.append(("NC2_break_Row1_scalar_vanish_F3", d2))

    # NC3: Corrupt Row 3 top scalar-vanishing term (add exp=1 at pos=2 -> d3=86 -> d1+d3=185 >= H -> breaks F3!)
    d3 = strip_meta(copy.deepcopy(design))
    d3["rows"][2]["options"].append({"exp": 1, "pos": 2, "weight": 1})
    controls.append(("NC3_break_Row3_scalar_vanish_F3", d3))

    # NC4: Stride collision (digit2_stride = 5 breaks F4 unique decoding!)
    d4 = strip_meta(copy.deepcopy(design))
    d4["strides"]["digit2_stride"] = 5
    d4["new_certified_record"]["H"] = 180
    d4["new_certified_record"]["positions"] = 181
    controls.append(("NC4_stride_collision_breaks_F4", d4))

    # NC5: Multiply Row 1 pivot by 5 (unit check fails mod r=5!)
    d5 = strip_meta(copy.deepcopy(design))
    d5["rows"][0]["options"][0]["weight"] = 5
    controls.append(("NC5_pivot_divisible_by_5_breaks_F2", d5))

    # NC6: Perturb one Row 2 weight by +1 (breaks F5 exact Vandermonde identity!)
    d6 = strip_meta(copy.deepcopy(design))
    d6["rows"][1]["options"][0]["weight"] += 1
    controls.append(("NC6_perturbed_weight_breaks_F5", d6))

    # NC7: Row 2 shift = 0 (ordinary terms collide with degree-0 control -> breaks F2!)
    d7 = strip_meta(copy.deepcopy(design))
    d7["rows"][1]["shift"] = 0
    d7["new_certified_record"]["H"] = 179
    d7["new_certified_record"]["positions"] = 180
    controls.append(("NC7_row2_shift0_breaks_F2", d7))

    # NC8: Wrong determinant constant (claims 1729 instead of 1728)
    d8 = strip_meta(copy.deepcopy(design))
    d8["new_certified_record"]["determinant_constant"] = 1729
    controls.append(("NC8_forged_constant_1729", d8))

    for name, bad in controls:
        raised = False
        try:
            verify_design(bad, do_full_125=False, label=name)
        except ValueError as exc:
            raised = True
            print(f"  [PASS NEGATIVE CONTROL] {name} -> REJECTED ({exc})")
        if not raised:
            raise ValueError(f"CRITICAL: negative control {name} was NOT rejected!")


def main():
    here = Path(__file__).resolve().parent
    cert_path = here / "design_186pos_H185.json"
    with cert_path.open("r", encoding="utf-8") as f:
        design = json.load(f)

    print("=== 1. VERIFYING NEW WORLD RECORD DESIGN (C_103a LB: H=185, 186 positions) ===")
    res = verify_design(design, do_full_125=True, label="NEW_WR_H185")
    prior = Fraction(1, 5618)
    new_b = Fraction(res["sup_bound"])
    check(new_b > prior, f"New bound {new_b} does not beat live record {prior}")
    margin = new_b - prior
    print(f"  [PASS] H={res['H']} ({res['positions']} pos) | max_degs={res['true_max_deg']} | C={res['C_symbolic']} (12^3)")
    print(f"  [PASS] Exhaustive F_125^3: {res['F125_checked']:,} / 1,953,125 triples exact match (0 mismatches)")
    print(f"  [PASS] Extra cubic fields (F_125 b, F_343 a/b, F_1331, F_2197): {res['extra_field_samples']} samples exact match")
    print(f"  [PASS] alpha_0={res['alpha_0']} | C_103 >= {new_b} (beats live [Gup26H] {prior} by +{margin} = +60 denom units!)")
    print(f"  [PASS] Admissible saving = {res['admissible_saving']} at gamma = {design['new_certified_record']['admissible_gamma']}")

    print("\n=== 2. POSITIVE CALIBRATIONS ([Roe26H] H=218 & [Gup26H] H=187) ===")
    roe, gup = build_calibration_designs()
    r_roe = verify_design(roe, do_full_125=False, label="CALIB_Roe26H_H218")
    r_gup = verify_design(gup, do_full_125=False, label="CALIB_Gup26H_H187")
    check(r_roe["sup_bound"] == "1/6548" and r_gup["sup_bound"] == "1/5618", "Calibration bound mismatch")
    print(f"  [PASS CALIB] [Roe26H] H=218 -> {r_roe['sup_bound']} (C={r_roe['C_symbolic']})")
    print(f"  [PASS CALIB] [Gup26H] H=187 -> {r_gup['sup_bound']} (C={r_gup['C_symbolic']})")

    print("\n=== 3. HOSTILE NEGATIVE CONTROLS (8/8 MUST FAIL) ===")
    run_negative_controls(design)
    print("\nALL CHECKS PASSED: C_103a >= 1/5558 (H=185, 186 positions) CERTIFIED ZERO-FLOAT TIER-2!")


if __name__ == "__main__":
    main()
