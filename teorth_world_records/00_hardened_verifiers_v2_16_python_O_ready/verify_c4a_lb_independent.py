#!/usr/bin/env python3
"""
Engine 1 Pure-Python Stdlib Independent Verifier for WR #61 (C_4a LB — Ternary Cap Set Constant).

Verifies `c4a_lb_cert.json` using 100% exact integer / Fraction arithmetic:
  - ZERO floats, ZERO float literals, ZERO `float()`, ZERO `ast.Assert`, ZERO non-stdlib imports.
  - Identical behavior under `python` and `python -O`.
  - Strict exact-key schema whitelisting, duplicate rejection, non-vacuity, and premise-direction guards.
  - Replays all 6 mathematical layers from scratch + 10 end-to-end forged negative controls.
"""

from collections import defaultdict
import copy
from fractions import Fraction
import json
import math
from pathlib import Path
import sys


class CertRejectError(ValueError):
    """Raised whenever a certificate fails any schema, combinatorial, or arithmetic invariant."""


def require(cond, msg):
    if not cond:
        raise CertRejectError(msg)


def check_exact_keys(obj, expected_keys, label):
    require(isinstance(obj, dict), f"{label}: must be a JSON object")
    got = set(obj.keys())
    if got != expected_keys:
        missing = sorted(expected_keys - got)
        extra = sorted(got - expected_keys)
        raise CertRejectError(f"{label}: key mismatch missing={missing} extra={extra}")


def is_exact_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def parse_frac(s, label):
    require(isinstance(s, str) and "/" in s, f"{label}: expected exact fraction string 'num/den'")
    parts = s.split("/")
    require(len(parts) == 2, f"{label}: malformed fraction string")
    try:
        num = int(parts[0])
        den = int(parts[1])
    except ValueError as exc:
        raise CertRejectError(f"{label}: non-integer fraction components") from exc
    require(den > 0, f"{label}: denominator must be strictly positive")
    return Fraction(num, den)


def ensure_no_json_floats(obj, path="root"):
    if isinstance(obj, float):
        raise CertRejectError(f"Forbidden JSON float at {path}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            ensure_no_json_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for idx, v in enumerate(obj):
            ensure_no_json_floats(v, f"{path}[{idx}]")


def load_strict_json(raw_text):
    def reject_float(s):
        raise CertRejectError(f"JSON float literal forbidden: {s!r}")

    def reject_constant(s):
        raise CertRejectError(f"JSON constant forbidden: {s!r}")

    def no_dup_pairs(pairs):
        obj = {}
        for k, v in pairs:
            if k in obj:
                raise CertRejectError(f"Duplicate JSON object key forbidden: {k!r}")
            obj[k] = v
        return obj

    try:
        return json.loads(
            raw_text,
            parse_float=reject_float,
            parse_constant=reject_constant,
            object_pairs_hook=no_dup_pairs,
        )
    except json.JSONDecodeError as exc:
        raise CertRejectError(f"Malformed JSON: {exc}") from exc


def verify_flag_table(ft):
    check_exact_keys(
        ft,
        {"widths", "residual_m", "n_profiles", "nonzero_masks", "expected_edges", "expected_mass", "eta"},
        "flag_table",
    )
    widths = ft["widths"]
    m = ft["residual_m"]
    n_prof = ft["n_profiles"]
    require(widths == [2, 2, 2, 2, 2], "flag_table: widths must equal [2,2,2,2,2]")
    require(is_exact_int(m) and m == 4, "flag_table: residual_m must equal 4")
    require(is_exact_int(n_prof) and n_prof == 3125, "flag_table: n_profiles must equal 3125")

    nz = ft["nonzero_masks"]
    require(isinstance(nz, list) and len(nz) > 0, "flag_table: nonzero_masks must be non-empty")
    masks = [0] * n_prof
    seen_idx = set()
    for entry in nz:
        require(isinstance(entry, list) and len(entry) == 2, "flag_table: bad mask entry")
        idx, mk = entry[0], entry[1]
        require(is_exact_int(idx) and 0 <= idx < n_prof, f"flag_table: profile index out of range: {idx}")
        require(is_exact_int(mk) and mk > 0 and mk < (1 << 15), f"flag_table: invalid mask at {idx}: {mk}")
        require(idx not in seen_idx, f"flag_table: duplicate profile index {idx}")
        seen_idx.add(idx)
        masks[idx] = mk

    rad = [1, 5, 25, 125, 625]
    bit_off = [0, 3, 6, 9, 12]
    dsize_tbl = [0, 1, 1, 1, 2]
    span_tbl = [1, 15, 210, 2520, 20160]

    def get_digs(p):
        return [(p // rad[j]) % 5 for j in range(5)]

    def rises_of(p):
        ds = get_digs(p)
        out = []
        for j in range(5):
            v = ds[j]
            if v == 0:
                for nv in (1, 2, 3):
                    out.append((bit_off[j] + nv - 1, j, nv, p + nv * rad[j]))
            elif v != 4:
                out.append((bit_off[j], j, 4, p + (4 - v) * rad[j]))
        return out

    def has_rise(p, j, nv):
        mk = masks[p]
        if mk == 0:
            return False
        v = (p // rad[j]) % 5
        b = bit_off[j] if v != 0 else (bit_off[j] + nv - 1)
        return ((mk >> b) & 1) == 1

    edge_cnt = 0
    total_mass = 0
    in_blks = [[] for _ in range(n_prof)]

    for p in range(n_prof):
        mk = masks[p]
        if mk == 0:
            continue
        ds = get_digs(p)
        sz = [dsize_tbl[ds[j]] for j in range(5)]
        r = sum(sz)
        require(r <= 4, f"flag_table: rank > 4 at profile {p}")
        fa = [sum(2 - sz[l] for l in range(j + 1, 5)) for j in range(5)]
        sh = sum(sz[j] * fa[j] for j in range(5))
        sw = span_tbl[r]
        sel = [(b, j, nv, q) for (b, j, nv, q) in rises_of(p) if (mk >> b) & 1]
        used_mask = 0
        for (b, _, _, _) in sel:
            used_mask |= (1 << b)
        require(used_mask == mk, f"flag_table: stray invalid bit in mask at profile {p}")
        require(1 <= len(sel) <= 2, f"flag_table: out-degree violation at profile {p}")
        blk0 = sel[0][1]
        require(all(j == blk0 for (_, j, _, _) in sel), f"flag_table: multiple outgoing blocks at {p}")
        for (_, j, _, q) in sel:
            edge_cnt += 1
            total_mass += (1 << (sh + r + fa[j])) * sw
            in_blks[q].append(j)

    for q in range(n_prof):
        bl = in_blks[q]
        if bl:
            require(len(bl) <= 2, f"flag_table: in-degree > 2 at profile {q}")
            b0 = bl[0]
            require(all(j == b0 for j in bl), f"flag_table: multiple incoming blocks at {q}")

    for p in range(n_prof):
        ds = get_digs(p)
        r = sum(dsize_tbl[ds[j]] for j in range(5))
        if r > 3:
            continue
        nxt = [(j, nv, q) for (_, j, nv, q) in rises_of(p)]
        ln = len(nxt)
        adj = [[False] * ln for _ in range(ln)]
        for a in range(ln):
            ix, _, x = nxt[a]
            for b in range(ln):
                if a == b:
                    continue
                iy, vy, _ = nxt[b]
                vv = 4 if ix == iy else vy
                if has_rise(x, iy, vv):
                    adj[a][b] = True
        for a in range(ln):
            for b in range(ln):
                if adj[a][b]:
                    if adj[b][a]:
                        require(nxt[a][0] == nxt[b][0], f"flag_table: cross-block 2-cycle at profile {p}")
                    for c in range(ln):
                        if adj[b][c] and adj[c][a]:
                            raise CertRejectError(f"flag_table: directed 3-cycle at profile {p}")

    require(is_exact_int(ft["expected_edges"]) and edge_cnt == ft["expected_edges"] and edge_cnt > 0,
            f"flag_table: edge count mismatch {edge_cnt} vs {ft['expected_edges']}")
    require(is_exact_int(ft["expected_mass"]) and total_mass == ft["expected_mass"] and total_mass > 0,
            f"flag_table: mass mismatch {total_mass} vs {ft['expected_mass']}")
    eta_calc = Fraction(31, 32) * Fraction(total_mass, 1 << 50)
    eta_decl = parse_frac(ft["eta"], "flag_table.eta")
    require(eta_decl > 0 and eta_decl <= eta_calc, f"flag_table: declared eta {eta_decl} > certified {eta_calc}")
    return eta_decl, edge_cnt, total_mass


def verify_pivot_code(pc):
    check_exact_keys(
        pc,
        {"k", "n", "s_max", "block_c", "euler_terms", "codewords", "B_cert"},
        "pivot_code",
    )
    k = pc["k"]
    n = pc["n"]
    s_max = pc["s_max"]
    c_blk = pc["block_c"]
    eu_t = pc["euler_terms"]
    cws = pc["codewords"]

    require(is_exact_int(k) and k >= 1, "pivot_code: k must be >= 1")
    require(is_exact_int(n) and n > k, "pivot_code: n must be > k")
    require(is_exact_int(s_max) and s_max >= 0, "pivot_code: s_max must be >= 0")
    require(is_exact_int(c_blk) and c_blk >= 127 and (c_blk % 2 == 1), "pivot_code: block_c must be odd >= 127")
    require(c_blk + k - n > k, "pivot_code: binomial tails overlap")
    require(is_exact_int(eu_t) and 1 <= eu_t <= 200, "pivot_code: euler_terms out of range")
    require(isinstance(cws, list) and len(cws) > 0, "pivot_code: codewords must be non-empty")

    seen_bm = set()
    all_dels = []
    area_num = 0
    for idx, entry in enumerate(cws):
        require(isinstance(entry, list) and len(entry) == 2, f"pivot_code: bad entry at {idx}")
        s_decl, bm = entry[0], entry[1]
        require(is_exact_int(s_decl) and 0 <= s_decl <= s_max, f"pivot_code: bad shift at {idx}")
        require(is_exact_int(bm) and bm > 0 and bm < (1 << n), f"pivot_code: bitmask out of range at {idx}")
        require(bm not in seen_bm, f"pivot_code: duplicate codeword bitmask at {idx}")
        seen_bm.add(bm)

        bits = [pos for pos in range(n) if (bm >> pos) & 1]
        require(len(bits) == k, f"pivot_code: popcount != k at {idx}")
        s_calc = sum(bits[r] - r for r in range(k))
        require(s_calc == s_decl, f"pivot_code: shift mismatch at {idx}: {s_calc} != {s_decl}")
        area_num += 1 << (s_max - s_calc)
        for pos in bits:
            all_dels.append(bm ^ (1 << pos))

    # Exact O(M log M) proof of pairwise Hamming distance >= 4 across ALL pairs:
    # Two distinct k-subsets share a (k-1)-deletion iff |P ^ P'| == 2!
    all_dels.sort()
    require(len(all_dels) == len(cws) * k, "pivot_code: deletion count mismatch")
    for i in range(len(all_dels) - 1):
        require(all_dels[i] < all_dels[i + 1], f"pivot_code: distance-2 collision detected at sorted deletion {i}")

    area = Fraction(area_num, 1 << s_max)
    # Certified Euler product lower bound: prod_{i=1}^{inf} (1 - 2^{-i}) > (1 - 2^{-eu_t}) * prod_{i=1}^{eu_t} (1 - 2^{-i})
    euler = Fraction((1 << eu_t) - 1, 1 << eu_t)
    for i in range(1, eu_t + 1):
        euler *= Fraction((1 << i) - 1, 1 << i)

    tail = sum(math.comb(c_blk, j) for j in range(k)) + sum(math.comb(c_blk, j) for j in range(c_blk + k - n, c_blk + 1))
    B_exact = euler * area * Fraction((1 << c_blk) - tail, 1 << c_blk)
    B_decl = parse_frac(pc["B_cert"], "pivot_code.B_cert")
    require(B_decl > 0 and B_decl < B_exact, f"pivot_code: declared B_cert {B_decl} >= certified {B_exact}")
    return B_decl, c_blk, len(cws), area


def verify_walk_27(wk):
    check_exact_keys(
        wk,
        {"t1", "t2", "dim", "atoms", "S1_0", "S1_1", "V1_0", "V1_L", "S2_0", "S2_1", "V2_0", "V2_L"},
        "walk_27",
    )
    require(wk["t1"] == 13 and wk["t2"] == 14 and wk["dim"] == 964, "walk_27: unexpected walk dimensions")
    atoms = wk["atoms"]
    require(isinstance(atoms, list) and len(atoms) == 27, "walk_27: must have exactly 27 atoms")
    require(all(is_exact_int(a) and 0 <= a < 256 for a in atoms), "walk_27: atom out of 8-bit range")
    require(len(set(atoms)) == 27, "walk_27: duplicate atoms")

    expected_vecs = {
        "S1_0": [-8, -8, 10, -2, 16, 16],
        "S1_1": [0, 6, 5, 1, 0, -6],
        "V1_0": [-10, -12, 12, -1, 19, 23],
        "V1_L": [0, 6, 5, 1, 0, -6],
        "S2_0": [0, 6, 2, 4, 0, -6],
        "S2_1": [-8, -8, 2, 6, 16, 16],
        "V2_0": [-9, 3, 9, -2, 4, -8],
        "V2_L": [-8, -8, 2, 6, 15, 16],
    }
    for k_name, exp_v in expected_vecs.items():
        require(wk[k_name] == exp_v, f"walk_27: score vector {k_name} tampered")

    # Verify exact 7-class atom counts & all 27^3 = 19,683 triples!
    def src0(r):
        return r & 1

    def dst0(r):
        return 1 - ((r >> 1) & 1)

    def marks(r):
        return sum((r >> i) & 1 for i in (2, 3, 5, 6, 7))

    def cls(r):
        key = 1000 * src0(r) + 100 * dst0(r) + 10 * marks(r) + (1 - ((r >> 4) & 1))
        tbl = {0: 0, 31: 1, 130: 2, 1021: 3, 1120: 4, 1141: 5, 151: 6}
        require(key in tbl, f"walk_27: atom {r} does not match any valid gadget class (key={key})")
        return tbl[key]

    cls_counts = [0] * 7
    cls_map = {}
    for a in atoms:
        c_id = cls(a)
        cls_counts[c_id] += 1
        cls_map[a] = c_id
    # Exact multiplicities for the 27-atom DEGKM gadget:
    # class 0 (1), class 1 (5), class 2 (5), class 3 (5), class 4 (5), class 5 (5), class 6 blocker (1)!
    require(cls_counts == [1, 5, 5, 5, 5, 5, 1], f"walk_27: invalid class histogram {cls_counts}")
    blocker_atoms = [a for a in atoms if cls_map[a] == 6]
    blocker = blocker_atoms[0]

    # Shifted score arrays (+20) matching Sync27 exact triple bounds
    sc1_0 = [v + 20 for v in wk["S1_0"]] + [20]
    sc1_1 = [v + 20 for v in wk["S1_1"]] + [20]
    vc1_0 = [v + 20 for v in wk["V1_0"]] + [20]
    vc1_L = [v + 20 for v in wk["V1_L"]] + [20]
    sc2_0 = [v + 20 for v in wk["S2_0"]] + [20]
    sc2_1 = [v + 20 for v in wk["S2_1"]] + [20]
    vc2_0 = [v + 20 for v in wk["V2_0"]] + [20]
    vc2_L = [v + 20 for v in wk["V2_L"]] + [20]

    checked = 0
    for x in atoms:
        cx = cls_map[x]
        for y in atoms:
            cy = cls_map[y]
            for z in atoms:
                checked += 1
                if ((((x ^ y) & z) | ((y ^ z) & x)) & 252) != 0:
                    continue
                cz = cls_map[z]
                s0 = src0(x) + src0(y) + src0(z)
                d0 = dst0(x) + dst0(y) + dst0(z)
                s1 = ((x >> 1) & 1) + ((y >> 1) & 1) + ((z >> 1) & 1)
                d1 = (1 - src0(x)) + (1 - src0(y)) + (1 - src0(z))
                unb = (x != blocker and y != blocker and z != blocker)
                if s0 == 1:
                    require(d0 == 1 and unb and sc1_0[cx] + sc1_0[cy] + sc1_0[cz] <= 60
                            and vc1_0[cx] + vc1_0[cy] + vc1_0[cz] <= 59,
                            f"walk_27: half-1 s0=1 law failed on ({x},{y},{z})")
                if d0 == 2:
                    require(s0 == 2 and unb and sc2_0[cx] + sc2_0[cy] + sc2_0[cz] <= 60
                            and vc2_0[cx] + vc2_0[cy] + vc2_0[cz] <= 59,
                            f"walk_27: half-1 d0=2 law failed on ({x},{y},{z})")
                if s0 != 2 and d0 != 1:
                    require(x == y == z, f"walk_27: half-1 equality lock failed on ({x},{y},{z})")
                if s1 == 1:
                    require(d1 == 1 and unb and sc1_1[cx] + sc1_1[cy] + sc1_1[cz] <= 60
                            and vc1_L[cx] + vc1_L[cy] + vc1_L[cz] <= 60,
                            f"walk_27: half-2 s1=1 law failed on ({x},{y},{z})")
                if d1 == 2:
                    require(s1 == 2 and unb and sc2_1[cx] + sc2_1[cy] + sc2_1[cz] <= 60
                            and vc2_L[cx] + vc2_L[cy] + vc2_L[cz] <= 60,
                            f"walk_27: half-2 d1=2 law failed on ({x},{y},{z})")
                if s1 != 2 and d1 != 1:
                    require(x == y == z, f"walk_27: half-2 equality lock failed on ({x},{y},{z})")

    require(checked == 19683, f"walk_27: checked {checked} != 19683")
    return checked


S40 = 10 ** 40


def ceil_div(a, b):
    return (a + b - 1) // b


def pow_up(num, den, e):
    res = S40
    base = ceil_div(num * S40, den)
    while e > 0:
        if e & 1:
            res = ceil_div(res * base, S40)
        e >>= 1
        if e > 0:
            base = ceil_div(base * base, S40)
    return res


def pow_down(num, den, e):
    res = S40
    base = (num * S40) // den
    while e > 0:
        if e & 1:
            res = (res * base) // S40
        e >>= 1
        if e > 0:
            base = (base * base) // S40
    return res


def rate_test_exact(z, x, b, R, eta, B_cert, c_blk):
    require(z > 0 and x > 0 and R > 0 and is_exact_int(b) and b >= c_blk and (b % 2 == 1),
            f"rate_test: invalid positive/odd inputs b={b}")
    a = z * eta * b * x / 3
    w = z * c_blk * B_cert / (3 * b * x)
    Rb_up = pow_up(R.numerator, R.denominator, b)
    q_up = ceil_div(Rb_up * a.denominator, a.numerator)
    lhs_up = pow_up(q_up, S40, c_blk * c_blk - 1)
    w_lo = pow_down(w.numerator, w.denominator, c_blk)
    rhs_lo = (w_lo * a.numerator) // a.denominator
    return lhs_up < rhs_lo


def mmul(A, B):
    return [
        [A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]],
        [A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]],
    ]


def mpow(A, e):
    R = [[1, 0], [0, 1]]
    B = A
    while e > 0:
        if e & 1:
            R = mmul(R, B)
        e >>= 1
        if e > 0:
            B = mmul(B, B)
    return R


def eval_walk_27_exact(Xi, Oi, wk):
    PORT1 = [(0, 0), (0, 0), (0, 1), (1, 0), (1, 1), (1, 1), (0, 1)]
    PORT2 = [(1, 1), (1, 1), (0, 1), (1, 0), (0, 0), (0, 0), (0, 1)]
    HOF = [0, 1, 0, 1, 0, 1, 1]
    S1_0, S1_1, V1_0, V1_L = wk["S1_0"], wk["S1_1"], wk["V1_0"], wk["V1_L"]
    S2_0, S2_1, V2_0, V2_L = wk["S2_0"], wk["S2_1"], wk["V2_0"], wk["V2_L"]

    cw_tbl = [
        (Oi ** 5, Oi ** 5, Oi ** 4, 0),
        (10 * (Xi ** 3) * (Oi ** 2), 5 * (Xi ** 3) * (Oi ** 2), 4 * (Xi ** 3) * Oi, 6 * (Xi ** 2) * (Oi ** 2)),
        (5 * (Xi ** 3) * (Oi ** 2), 5 * (Xi ** 3) * (Oi ** 2), 2 * (Xi ** 3) * Oi, 3 * (Xi ** 2) * (Oi ** 2)),
        (10 * (Xi ** 2) * (Oi ** 3), 5 * (Xi ** 2) * (Oi ** 3), 6 * (Xi ** 2) * (Oi ** 2), 4 * Xi * (Oi ** 3)),
        (5 * (Xi ** 2) * (Oi ** 3), 5 * (Xi ** 2) * (Oi ** 3), 3 * (Xi ** 2) * (Oi ** 2), 2 * Xi * (Oi ** 3)),
        (10 * (Xi ** 4) * Oi, 5 * (Xi ** 4) * Oi, 2 * (Xi ** 4), 8 * (Xi ** 3) * Oi),
        (2 * (Xi ** 5), Xi ** 5, 0, 2 * (Xi ** 4)),
    ]

    def sm(half, kind, af=None):
        M = [[0, 0], [0, 0]]
        for c in range(7):
            if af is not None and HOF[c] != af:
                continue
            i, j = PORT1[c] if half == 1 else PORT2[c]
            M[i][j] += cw_tbl[c][kind]
        return M

    mid = mmul(mpow(sm(1, 0), 12), mpow(sm(2, 0), 13))
    Ka = [[0, 0], [0, 0]]
    for a in (0, 1):
        for d in (0, 1):
            P = mmul(mmul(sm(1, 1, a), mid), sm(2, 2 + d))
            Ka[a][d] = P[0][0] + P[1][1]

    def bad1(s0, s1, v0, vL):
        K = [[0, 0], [0, 0]]
        for sp in (0, 1):
            for oc in (0, 1):
                dp = [defaultdict(int), defaultdict(int)]
                for c in range(6):
                    if HOF[c] == oc and PORT1[c][0] == sp:
                        dp[PORT1[c][1]][v0[c]] += cw_tbl[c][1]
                for step in range(1, 26):
                    ndp = [defaultdict(int), defaultdict(int)]
                    pts, ksc = (PORT1, s0) if step < 13 else (PORT2, s1)
                    agg = defaultdict(int)
                    for c in range(6):
                        agg[(pts[c][0], pts[c][1], ksc[c])] += cw_tbl[c][0]
                    for (ii, jj, ds), w in agg.items():
                        dst = ndp[jj]
                        for sc, val in dp[ii].items():
                            dst[sc + ds] += val * w
                    dp = ndp
                for c in range(6):
                    if PORT2[c][1] == sp:
                        sb = sum(val for sc, val in dp[PORT2[c][0]].items() if sc + vL[c] < 0)
                        K[oc][0] += sb * cw_tbl[c][2]
                        K[oc][1] += sb * cw_tbl[c][3]
        return K

    def bad2():
        K = [[0, 0], [0, 0]]
        for sp in (0, 1):
            for oc in (0, 1):
                dp = [defaultdict(int), defaultdict(int)]
                for c in range(6):
                    if HOF[c] == oc and PORT1[c][0] == sp:
                        dp[PORT1[c][1]][(V1_0[c], V2_0[c])] += cw_tbl[c][1]
                for step in range(1, 26):
                    ndp = [defaultdict(int), defaultdict(int)]
                    pts, k1, k2 = (PORT1, S1_0, S2_0) if step < 13 else (PORT2, S1_1, S2_1)
                    agg = defaultdict(int)
                    for c in range(6):
                        agg[(pts[c][0], pts[c][1], k1[c], k2[c])] += cw_tbl[c][0]
                    for (ii, jj, d1, d2), w in agg.items():
                        dst = ndp[jj]
                        for (c1, c2), val in dp[ii].items():
                            dst[(c1 + d1, c2 + d2)] += val * w
                    dp = ndp
                for c in range(6):
                    if PORT2[c][1] == sp:
                        d1, d2 = V1_L[c], V2_L[c]
                        sb = sum(val for (c1, c2), val in dp[PORT2[c][0]].items() if (c1 + d1 < 0) or (c2 + d2 < 0))
                        K[oc][0] += sb * cw_tbl[c][2]
                        K[oc][1] += sb * cw_tbl[c][3]
        return K

    B1 = bad1(S1_0, S1_1, V1_0, V1_L)
    B2 = bad1(S2_0, S2_1, V2_0, V2_L)
    K1 = [[Ka[i][j] - B1[i][j] - B2[i][j] for j in (0, 1)] for i in (0, 1)]
    B12 = bad2()
    K2 = [[Ka[i][j] - B12[i][j] for j in (0, 1)] for i in (0, 1)]
    return K1, K2


def check_perron_2x2(K, J, X_scale, t_frac, label):
    require(isinstance(J, list) and len(J) == 2 and all(isinstance(row, list) and len(row) == 2 for row in J),
            f"{label}: J must be a 2x2 integer matrix")
    for i in (0, 1):
        for j in (0, 1):
            require(is_exact_int(J[i][j]) and J[i][j] > 0, f"{label}: J[{i}][{j}] must be positive int")
            require(K[i][j] > 0, f"{label}: K[{i}][{j}] must be positive")
    den_s = (X_scale ** 134) * (t_frac.numerator ** 964)
    num_s = (10 ** 12) * (t_frac.denominator ** 964)
    for i in (0, 1):
        for j in (0, 1):
            require(J[i][j] * den_s <= K[i][j] * num_s, f"{label}: J[{i}][{j}] exceeds scaled exact K[{i}][{j}]")
    J_thr = 10 ** 12 + 1
    require(J[0][0] < J_thr and J[0][1] > 0, f"{label}: Perron positivity precondition failed")
    require((J_thr - J[0][0]) * (J_thr - J[1][1]) <= J[0][1] * J[1][0],
            f"{label}: Perron-Collatz-Wielandt spectral dominance failed")


def verify_cert_dict(cert):
    ensure_no_json_floats(cert)
    check_exact_keys(
        cert,
        {"schema", "constant", "direction", "flag_table", "pivot_code", "walk_27", "bootstrap_rounds", "target_1d", "target_2d"},
        "root",
    )
    require(cert["schema"] == "c4a_lb_capset_exact_v1", "root: invalid schema")
    require(cert["constant"] == "C_4a" and cert["direction"] == "LB", "root: constant/direction mismatch")

    eta, edge_cnt, mass = verify_flag_table(cert["flag_table"])
    B_cert, c_blk, n_cw, area = verify_pivot_code(cert["pivot_code"])
    triples = verify_walk_27(cert["walk_27"])

    rounds = cert["bootstrap_rounds"]
    require(isinstance(rounds, list) and len(rounds) >= 1, "bootstrap_rounds: must be non-empty")

    prev_z_cert = Fraction(2, 1)
    for r_idx, rd in enumerate(rounds):
        label = f"round[{r_idx}]"
        check_exact_keys(
            rd,
            {"round", "z_in", "b", "s", "v", "p", "q", "X_scale", "Xi", "Oi", "t_1d", "J_1d", "t_2d", "J_2d"},
            label,
        )
        require(is_exact_int(rd["round"]) and rd["round"] == r_idx, f"{label}: round index mismatch")
        z_in = parse_frac(rd["z_in"], f"{label}.z_in")
        if r_idx == 0:
            require(z_in == Fraction(2, 1), f"{label}: round 0 must start at unconditional seed z_in = 2/1")
        else:
            require(z_in > 0 and z_in <= prev_z_cert, f"{label}: z_in {z_in} exceeds prior certified {prev_z_cert}")

        bs = rd["b"]
        require(isinstance(bs, list) and len(bs) == 4 and all(is_exact_int(bv) for bv in bs), f"{label}: bad b vector")
        b_s, b_v, b_p, b_q = bs[0], bs[1], bs[2], bs[3]

        s = parse_frac(rd["s"], f"{label}.s")
        v = parse_frac(rd["v"], f"{label}.v")
        p = parse_frac(rd["p"], f"{label}.p")
        q = parse_frac(rd["q"], f"{label}.q")

        require(rate_test_exact(z_in, Fraction(1, 22), b_s, s, eta, B_cert, c_blk), f"{label}: rate_test(s) failed")
        D_val = 12 + 44 * s
        require(rate_test_exact(z_in, Fraction(1, 1) / D_val, b_v, v, eta, B_cert, c_blk), f"{label}: rate_test(v) failed")
        N_val = 48 + 2 * D_val * v
        require(rate_test_exact(z_in, (4 + 4 * z_in) / N_val, b_p, p, eta, B_cert, c_blk), f"{label}: rate_test(p) failed")
        require(rate_test_exact(z_in, Fraction(1, 16), b_q, q, eta, B_cert, c_blk), f"{label}: rate_test(q) failed")

        X_scale = rd["X_scale"]
        Xi = rd["Xi"]
        Oi = rd["Oi"]
        require(is_exact_int(X_scale) and X_scale > 0, f"{label}: X_scale must be positive int")
        require(is_exact_int(Xi) and Xi > 0 and is_exact_int(Oi) and Oi > 0, f"{label}: Xi, Oi must be positive ints")
        require(Fraction(Xi, X_scale) < N_val * p, f"{label}: Xi/X_scale >= N*p")
        require(Fraction(Oi, X_scale) < 64 + 128 * q, f"{label}: Oi/X_scale >= 64 + 128*q")

        K1, K2 = eval_walk_27_exact(Xi, Oi, cert["walk_27"])
        t1d = parse_frac(rd["t_1d"], f"{label}.t_1d")
        t2d = parse_frac(rd["t_2d"], f"{label}.t_2d")
        require(t1d > 2 and t2d > 2, f"{label}: trivial target <= 2")
        check_perron_2x2(K1, rd["J_1d"], X_scale, t1d, f"{label}.1D")
        check_perron_2x2(K2, rd["J_2d"], X_scale, t2d, f"{label}.2D")
        prev_z_cert = t2d

    t1d_final = parse_frac(cert["target_1d"], "root.target_1d")
    t2d_final = parse_frac(cert["target_2d"], "root.target_2d")
    last_t1d = parse_frac(rounds[-1]["t_1d"], "last.t_1d")
    last_t2d = parse_frac(rounds[-1]["t_2d"], "last.t_2d")
    require(t1d_final <= last_t1d and t2d_final <= last_t2d, "root: claimed targets exceed final certified round")
    # Strict improvement over [Don2026-4a] (22297163382 / 10^10)
    require(t1d_final > Fraction(22297163382, 10 ** 10), "root: target_1d does not beat Don2026-4a 2D")
    require(t2d_final > Fraction(22297163382, 10 ** 10), "root: target_2d does not beat Don2026-4a 2D")

    return {
        "eta": eta,
        "edges": edge_cnt,
        "mass": mass,
        "B_cert": B_cert,
        "n_cw": n_cw,
        "area": area,
        "triples": triples,
        "rounds": len(rounds),
        "target_1d": t1d_final,
        "target_2d": t2d_final,
    }


def run_negative_controls(base_cert):
    controls = []

    def nc1_unknown_key(c):
        c["bogus_extra_key"] = 1
    controls.append(("NC1_unknown_root_key", nc1_unknown_key))

    def nc2_dup_flag_idx(c):
        c["flag_table"]["nonzero_masks"].append(list(c["flag_table"]["nonzero_masks"][0]))
    controls.append(("NC2_duplicate_flag_profile", nc2_dup_flag_idx))

    def nc3_flag_outdeg_tamper(c):
        # Set 3 bits in block 0 on profile 0 (violates out-degree <= 2)
        for pair in c["flag_table"]["nonzero_masks"]:
            if pair[0] == 0:
                pair[1] = 7
                return
        c["flag_table"]["nonzero_masks"].append([0, 7])
    controls.append(("NC3_flag_table_outdeg3", nc3_flag_outdeg_tamper))

    def nc4_pivot_dist2_collision(c):
        # Flip one bit-pair of codeword 0 to create exact Hamming distance 2 collision
        s0, bm0 = c["pivot_code"]["codewords"][0]
        # bm0 = 1023 (bits 0..9); move bit 9 to bit 10 -> shift=1, dist=2!
        bm_bad = (bm0 ^ (1 << 9)) | (1 << 10)
        c["pivot_code"]["codewords"].append([s0 + 1, bm_bad])
    controls.append(("NC4_pivot_distance2_collision", nc4_pivot_dist2_collision))

    def nc5_sync_atom_tamper(c):
        c["walk_27"]["atoms"][0] = 255
    controls.append(("NC5_sync27_atom_tamper", nc5_sync_atom_tamper))

    def nc6_rate_test_inflation(c):
        s_fr = parse_frac(c["bootstrap_rounds"][0]["s"], "nc6")
        s_bad = s_fr + Fraction(1, 10 ** 6)
        c["bootstrap_rounds"][0]["s"] = f"{s_bad.numerator}/{s_bad.denominator}"
    controls.append(("NC6_rate_test_s_inflation", nc6_rate_test_inflation))

    def nc7_xi_bound_violation(c):
        c["bootstrap_rounds"][0]["Xi"] += 10 ** 7
    controls.append(("NC7_xi_exceeds_Np", nc7_xi_bound_violation))

    def nc8_target_overclaim(c):
        t_fr = parse_frac(c["bootstrap_rounds"][-1]["t_2d"], "nc8")
        t_bad = t_fr + Fraction(1, 10 ** 10)
        s_bad = f"{t_bad.numerator}/{t_bad.denominator}"
        c["bootstrap_rounds"][-1]["t_2d"] = s_bad
        c["target_2d"] = s_bad
    controls.append(("NC8_target_2d_overclaim", nc8_target_overclaim))

    def nc9_round_chain_break(c):
        z_fr = parse_frac(c["bootstrap_rounds"][1]["z_in"], "nc9")
        z_bad = z_fr + Fraction(1, 10 ** 6)
        c["bootstrap_rounds"][1]["z_in"] = f"{z_bad.numerator}/{z_bad.denominator}"
    controls.append(("NC9_bootstrap_chain_break", nc9_round_chain_break))

    def nc10_empty_rounds(c):
        c["bootstrap_rounds"] = []
    controls.append(("NC10_empty_bootstrap_rounds", nc10_empty_rounds))

    passed = 0
    total_nc = len(controls) + 2
    for name, mutator in controls:
        forged = copy.deepcopy(base_cert)
        mutator(forged)
        rejected = False
        reason = ""
        try:
            verify_cert_dict(forged)
        except CertRejectError as err:
            rejected = True
            reason = str(err)
        require(rejected, f"NEGATIVE CONTROL FAILED TO REJECT: {name}")
        passed += 1
        print(f"  [NC PASS {passed:2d}/{total_nc}] {name} -> REJECTED ({reason})")

    for jname, jtxt in (
        ("NC11_dup_key_float_json", '{"a": 1.5, "a": 1}'),
        ("NC12_sci_float_json", '{"a": 1E5}'),
    ):
        rejected = False
        reason = ""
        try:
            load_strict_json(jtxt)
        except CertRejectError as err:
            rejected = True
            reason = str(err)
        require(rejected, f"NEGATIVE CONTROL FAILED TO REJECT: {jname}")
        passed += 1
        print(f"  [NC PASS {passed:2d}/{total_nc}] {jname} -> REJECTED ({reason})")
    return passed


def main():
    cert_path = Path(__file__).resolve().parent / "c4a_lb_cert.json"
    if len(sys.argv) > 1:
        cert_path = Path(sys.argv[1]).resolve()
    raw = load_strict_json(cert_path.read_text(encoding="utf-8"))
    res = verify_cert_dict(raw)
    print("ENGINE 1 (PYTHON STDLIB, ZERO-FLOAT, EXACT-INTEGER) PASS: C_4a LB (WR #61)")
    print(f"  FlagTable22222+: {res['edges']} edges, mass={res['mass']}, eta={res['eta']}")
    print(f"  PivotCodeS34   : {res['n_cw']} codewords, area={res['area']}, B(127) > {res['B_cert']}")
    print(f"  Sync27 triples : {res['triples']}/19683 verified")
    print(f"  Bootstrap      : {res['rounds']} exact rational rounds (z0=2 -> target)")
    print(f"  Certified 1D   : C_4a > {res['target_1d']}")
    print(f"  Certified 2D   : C_4a > {res['target_2d']}")
    nc_ok = run_negative_controls(raw)
    print(f"  Negative ctrls : {nc_ok}/{nc_ok} forged certificates REJECTED (optimize_flag={not __debug__})")


if __name__ == "__main__":
    main()
