"""
Wave-18 Hostile Referee #10B — Zero-Shared-Code Independent Verifier for WR-1:
C_103a (Heilbronn triangle saving exponent) Lower Bound >= 1/5558.

Checks ONLY design_186pos_H185.json from scratch (zero floats, zero asserts):
  - Strict JSON schema (no floats, no duplicate keys)
  - F1: Symbolic Frobenius polynomial expansion + exact base-field scalar-vanishing proof
        (cyclic shift invariance in Z[x0,x1,x2]) + degree window [0, H]
  - F2: Exact constant column R_1(x)(0) = N(x)^2, R_2(x)(0) = c_0(x) N(x)^2 (no ordinary const),
        plus exhaustive rank<=1 implication over all 15,376 nonzero pairs in F_125^x
  - F3: Crude degree exclusion deg(R_1) + deg(R_3) < H AND exact sumset exclusion
  - F4: Exhaustive unique decoding at total degree H (mu1 + mu3 = s2, A = T_1, D = T_2)
  - F5: Characteristic-0 symbolic alternation in Z[x0..z2] = (C/3) V0 V1 V2 with C = 2^a 3^b unit mod r>=5,
        EXHAUSTIVE [t^H] det(R(x),R(y),R(z)) == C N(V(x,y,z)) over ALL 125^3 = 1,953,125 triples
        in F_125 (under TWO distinct irreducible cubics!), plus deterministic multi-field checks
        over F_343, F_1331, F_2197
  - Scale arithmetic: alpha_0 = 60H + 15, supremum = 2/(alpha_0 + 1) = 1/5558 > 1/5618 ([Gup26H])
"""

import itertools
import sys
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

from ref10b_iv import VerificationError, load_strict_json, parse_exact_frac, require


def poly_mod_mul(a: list[int], b: list[int], irr: tuple[int, int, int], p: int) -> tuple[int, int, int]:
    """Multiply two elements of F_p[t]/(t^3 + c2 t^2 + c1 t + c0), irr = (c0, c1, c2)."""
    res = [0, 0, 0, 0, 0]
    for i in range(3):
        ai = a[i]
        if ai:
            for j in range(3):
                res[i + j] = (res[i + j] + ai * b[j]) % p
    c0, c1, c2 = irr
    for deg in (4, 3):
        coef = res[deg]
        if coef:
            shift = deg - 3
            res[shift] = (res[shift] - coef * c0) % p
            res[shift + 1] = (res[shift + 1] - coef * c1) % p
            res[shift + 2] = (res[shift + 2] - coef * c2) % p
            res[deg] = 0
    return (res[0], res[1], res[2])


def is_irreducible_cubic(irr: tuple[int, int, int], p: int) -> bool:
    c0, c1, c2 = irr
    for x in range(p):
        val = (x * x * x + c2 * x * x + c1 * x + c0) % p
        if val == 0:
            return False
    return True


def find_irreducible_cubics(p: int, count: int = 2) -> list[tuple[int, int, int]]:
    found = []
    for c0 in range(1, p):
        for c1 in range(p):
            for c2 in range(p):
                irr = (c0, c1, c2)
                if is_irreducible_cubic(irr, p):
                    found.append(irr)
                    if len(found) >= count:
                        return found
    raise VerificationError(f"Could not find {count} irreducible cubics mod {p}")


class CubicField:
    """Exact arithmetic in F_{p^3} = F_p[theta]/(theta^3 + c2 theta^2 + c1 theta + c0)."""

    def __init__(self, p: int, irr: tuple[int, int, int]) -> None:
        require(is_irreducible_cubic(irr, p), f"Cubic {irr} is reducible mod {p}")
        self.p = p
        self.irr = irr
        self.q = p * p * p
        # Build all elements as 3-tuples (c0, c1, c2)
        self.elems = [(a, b, c) for a in range(p) for b in range(p) for c in range(p)]
        self.idx = {e: i for i, e in enumerate(self.elems)}
        # Precompute traces of theta^0 .. theta^6
        # By Newton's identities for t^3 + c2 t^2 + c1 t + c0 = 0:
        # Tr(1) = 3, Tr(theta) = -c2, Tr(theta^2) = c2^2 - 2 c1
        # Tr(theta^k) = -c2 Tr(theta^{k-1}) - c1 Tr(theta^{k-2}) - c0 Tr(theta^{k-3})
        c0, c1, c2 = irr
        tr_pow = [3 % p, (-c2) % p, (c2 * c2 - 2 * c1) % p]
        for k in range(3, 7):
            tr_pow.append((-c2 * tr_pow[k - 1] - c1 * tr_pow[k - 2] - c0 * tr_pow[k - 3]) % p)
        self.tr_pow = tr_pow
        # Precompute theta^s for s = 0..4 as elements
        self.theta_pows = [(1 % p, 0, 0)]
        th = (0, 1 % p, 0)
        for _ in range(4):
            self.theta_pows.append(self.mul(self.theta_pows[-1], th))

    def add(self, a: tuple[int, int, int], b: tuple[int, int, int]) -> tuple[int, int, int]:
        p = self.p
        return ((a[0] + b[0]) % p, (a[1] + b[1]) % p, (a[2] + b[2]) % p)

    def sub(self, a: tuple[int, int, int], b: tuple[int, int, int]) -> tuple[int, int, int]:
        p = self.p
        return ((a[0] - b[0]) % p, (a[1] - b[1]) % p, (a[2] - b[2]) % p)

    def mul(self, a: tuple[int, int, int], b: tuple[int, int, int]) -> tuple[int, int, int]:
        return poly_mod_mul(list(a), list(b), self.irr, self.p)

    def pow(self, a: tuple[int, int, int], e: int) -> tuple[int, int, int]:
        res = (1 % self.p, 0, 0)
        base = a
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            e >>= 1
            if e > 0:
                base = self.mul(base, base)
        return res

    def frob(self, a: tuple[int, int, int]) -> tuple[int, int, int]:
        return self.pow(a, self.p)

    def trace(self, a: tuple[int, int, int]) -> int:
        p = self.p
        tp = self.tr_pow
        return (a[0] * tp[0] + a[1] * tp[1] + a[2] * tp[2]) % p

    def norm(self, a: tuple[int, int, int]) -> int:
        f1 = self.frob(a)
        f2 = self.frob(f1)
        prod = self.mul(self.mul(a, f1), f2)
        require(prod[1] == 0 and prod[2] == 0, "Norm did not land in base field F_p")
        return prod[0]

    def build_row_polys(self, elem: tuple[int, int, int], design: dict, H: int) -> tuple[list[int], list[int], list[int]]:
        p = self.p
        sc = design["strides"]["coord_stride"]
        s1 = design["strides"]["digit1_stride"]
        s2 = design["strides"]["digit2_stride"]
        tc = design["target_levels"]["coord_target"]

        x0 = elem
        x1 = self.frob(x0)
        x2 = self.frob(x1)
        # Precompute x_i^e for e in 0..max_exp
        max_exp = 2
        for row in design["rows"]:
            max_exp = max(max_exp, row["top_exp"])
            for opt in row["options"]:
                max_exp = max(max_exp, opt["exp"])
        pows = [[(1 % p, 0, 0)] for _ in range(3)]
        for idx_f, xf in enumerate((x0, x1, x2)):
            for _ in range(max_exp):
                pows[idx_f].append(self.mul(pows[idx_f][-1], xf))
        norm_val = self.norm(x0)
        norm2 = (norm_val * norm_val) % p

        rows_out: list[list[int]] = []
        for row in design["rows"]:
            poly = [0] * (H + 1)
            shift = row["shift"]
            kind = row["kind"]
            tw = row["top_weight"] % p
            te = row["top_exp"]
            x2_top = pows[2][te]
            opts = row["options"]
            # Group options by pos for speed
            by_pos: dict[int, tuple[int, int, int]] = {}
            by_pos_f1: dict[int, tuple[int, int, int]] = {}
            for opt in opts:
                pos = opt["pos"]
                e = opt["exp"]
                w = opt["weight"] % p
                term0 = tuple((w * c) % p for c in pows[0][e])
                term1 = tuple((w * c) % p for c in pows[1][e])
                by_pos[pos] = self.add(by_pos[pos], term0) if pos in by_pos else term0
                by_pos_f1[pos] = self.add(by_pos_f1[pos], term1) if pos in by_pos_f1 else term1
            for b_pos, val0 in by_pos.items():
                for e_pos, val1 in by_pos_f1.items():
                    z_elem = self.mul(self.mul(val0, val1), x2_top)
                    if tw != 1:
                        z_elem = tuple((tw * c) % p for c in z_elem)
                    base_pos = s1 * b_pos + s2 * e_pos + shift
                    if kind == "coord":
                        for mu in range(3):
                            c_val = z_elem[mu]
                            if c_val:
                                deg = sc * mu + base_pos
                                require(0 <= deg <= H, f"Field coord term degree {deg} out of [0, {H}]")
                                poly[deg] = (poly[deg] + c_val) % p
                    elif kind == "trace":
                        for s_idx in range(5):
                            deg = sc * (tc - s_idx) + base_pos
                            tr_val = self.trace(self.mul(self.theta_pows[s_idx], z_elem))
                            if tr_val:
                                require(0 <= deg <= H, f"Field trace term degree {deg} out of [0, {H}]")
                                poly[deg] = (poly[deg] + tr_val) % p
                    else:
                        raise VerificationError(f"Unknown row kind: {kind!r}")
            if row["control_term"]:
                ctrl = (x0[0] * norm2) % p
                poly[0] = (poly[0] + ctrl) % p
            rows_out.append(poly)
        return rows_out[0], rows_out[1], rows_out[2]


def verify_c103a_lb(cert_path: Path, run_exhaustive_f125: bool = True) -> dict:
    data = load_strict_json(cert_path)
    require(isinstance(data, dict), "Top-level JSON must be object")
    rec = data["new_certified_record"]
    strides = data["strides"]
    targets = data["target_levels"]
    rows = data["rows"]
    require(len(rows) == 3, "Design must have exactly 3 rows")

    H = rec["H"]
    positions = rec["positions"]
    alpha0 = rec["alpha_0"]
    det_const = rec["determinant_constant"]
    sup_bound = parse_exact_frac(rec["supremum_bound"], "supremum_bound")
    adm_saving = parse_exact_frac(rec["admissible_saving"], "admissible_saving")
    adm_gamma = parse_exact_frac(rec["admissible_gamma"], "admissible_gamma")

    sc = strides["coord_stride"]
    s1 = strides["digit1_stride"]
    s2 = strides["digit2_stride"]
    tc = targets["coord_target"]
    t1 = targets["digit1_target"]
    t2 = targets["digit2_target"]

    require(isinstance(H, int) and H >= 1, "H must be positive int")
    require(positions == H + 1, f"positions={positions} != H+1={H+1}")
    require(alpha0 == 60 * H + 15, f"alpha0={alpha0} != 60H+15={60*H+15}")
    require(sup_bound == Fraction(2, alpha0 + 1), f"supremum_bound mismatch: {sup_bound} != {Fraction(2, alpha0+1)}")
    require(Fraction(0, 1) <= adm_gamma < Fraction(1, 1), f"admissible_gamma out of [0,1): {adm_gamma}")
    require(
        adm_saving == (2 * adm_gamma) / (alpha0 + adm_gamma),
        f"admissible_saving formula mismatch: {adm_saving}",
    )
    require(sup_bound > Fraction(1, 5618), f"Does not beat live [Gup26H] 1/5618: {sup_bound}")

    # Check row kinds & control placement
    row_by_idx = {r["row_index"]: r for r in rows}
    require(set(row_by_idx.keys()) == {1, 2, 3}, "row_index must be {1, 2, 3}")
    r1, r2, r3 = row_by_idx[1], row_by_idx[2], row_by_idx[3]
    require(r1["kind"] == "coord" and not r1["control_term"], "Row 1 must be non-control coord row")
    require(r2["kind"] == "trace" and r2["control_term"], "Row 2 must be control trace row")
    require(r3["kind"] == "coord" and not r3["control_term"], "Row 3 must be non-control coord row")
    require(tc == 4, "coord_target must be 4 for cubic power basis 1, theta, theta^2")

    # =========================================================================
    # F1 & F2 (Symbolic Frobenius verification in Z[x0, x1, x2])
    # =========================================================================
    # Build symbolic field-value polynomial Z(b, e) = sum c * x0^a * x1^d * x2^j for each row
    # Also track nonzero positions after exact cyclic-invariance scalar vanishing
    row_nonzero_positions: list[set[int]] = []
    row_max_deg: list[int] = []
    row_const_sym: list[dict[tuple[int, int, int], int]] = []

    for r in (r1, r2, r3):
        opts = r["options"]
        require(len(opts) > 0, f"Row {r['row_index']} has no options")
        shift = r["shift"]
        tw = r["top_weight"]
        te = r["top_exp"]
        require(isinstance(shift, int) and shift >= 0, "Negative row shift")
        require(isinstance(tw, int) and isinstance(te, int) and te >= 0, "Invalid top_weight/top_exp")

        # Group options by pos: map pos -> dict[exp -> weight]
        by_pos: dict[int, dict[int, int]] = defaultdict(lambda: defaultdict(int))
        for opt in opts:
            pos = opt["pos"]
            exp = opt["exp"]
            wt = opt["weight"]
            require(isinstance(pos, int) and pos >= 0, "Option pos must be >= 0")
            require(isinstance(exp, int) and exp >= 0, "Option exp must be >= 0")
            require(isinstance(wt, int), "Option weight must be int")
            by_pos[pos][exp] += wt

        # Map position -> symbolic polynomial dict[(a, d, j) -> coeff]
        # For coord row: keep per-(mu, pos) check; for trace row: per-(s, pos)
        nz_pos: set[int] = set()
        const_poly: dict[tuple[int, int, int], int] = defaultdict(int)
        for b_pos, d0 in by_pos.items():
            for e_pos, d1 in by_pos.items():
                # Form Z polynomial in (x0, x1, x2)
                z_poly: dict[tuple[int, int, int], int] = defaultdict(int)
                for a, wa in d0.items():
                    if wa == 0:
                        continue
                    for d, wd in d1.items():
                        if wd == 0:
                            continue
                        coeff = wa * wd * tw
                        if coeff:
                            z_poly[(a, d, te)] += coeff
                z_poly = {k: v for k, v in z_poly.items() if v != 0}
                if not z_poly:
                    continue
                # Check cyclic-shift invariance: Z(x0, x1, x2) == Z(x1, x2, x0)
                # Under cyclic Frobenius shift (x0,x1,x2)->(x1,x2,x0), monomial (a,d,j) maps to (j,a,d)
                z_shifted = {(j, a, d): v for (a, d, j), v in z_poly.items()}
                is_base_scalar = (z_poly == z_shifted)
                base_p = s1 * b_pos + s2 * e_pos + shift
                if r["kind"] == "coord":
                    for mu in range(3):
                        if mu > 0 and is_base_scalar:
                            # Exact algebraic vanishing: c_1(Z) = c_2(Z) = 0 for all Z in F_r
                            continue
                        deg = sc * mu + base_p
                        require(0 <= deg <= H, f"F1 violation: row {r['row_index']} degree {deg} not in [0, {H}]")
                        nz_pos.add(deg)
                        if deg == 0:
                            require(mu == 0, "Degree 0 with mu > 0")
                            for mon, cf in z_poly.items():
                                const_poly[mon] += cf
                else:
                    # Trace row
                    for s_idx in range(5):
                        deg = sc * (tc - s_idx) + base_p
                        require(0 <= deg <= H, f"F1 violation: trace row degree {deg} not in [0, {H}]")
                        nz_pos.add(deg)
                        if deg == 0:
                            raise VerificationError("F2b violation: ordinary trace term reaches position 0")
        const_poly = {k: v for k, v in const_poly.items() if v != 0}
        row_nonzero_positions.append(nz_pos)
        max_d = max(nz_pos) if nz_pos else 0
        require(max_d == r["expected_max_degree"],
                f"Row {r['row_index']} max degree {max_d} != expected {r['expected_max_degree']}")
        row_max_deg.append(max_d)
        row_const_sym.append(const_poly)

    # F2a: Row 1 constant term MUST be exact N(x)^2 = 1 * x0^2 x1^2 x2^2
    require(row_const_sym[0] == {(2, 2, 2): 1},
            f"F2a violation: Row 1 constant term is {row_const_sym[0]}, expected {{(2,2,2): 1}}")
    # F2b: Row 2 has NO ordinary constant term (checked above: deg > 0 for all ordinary terms)
    require(0 not in row_nonzero_positions[1], "F2b violation: Row 2 ordinary term at position 0")

    # =========================================================================
    # F3: Control exclusion (crude AND exact sumset)
    # =========================================================================
    require(row_max_deg[0] + row_max_deg[2] < H,
            f"F3 crude violation: deg(R1)+deg(R3) = {row_max_deg[0]}+{row_max_deg[2]} >= {H}")
    for p1 in row_nonzero_positions[0]:
        require((H - p1) not in row_nonzero_positions[2],
                f"F3 exact sumset violation: {p1} + {H - p1} = {H}")

    # =========================================================================
    # F4: Exhaustive unique decoding at total degree H
    # =========================================================================
    # Enumerate all triples of (coord_idx, b_pos, e_pos) across rows 1, 2, 3
    pos_sets = [sorted({opt["pos"] for opt in r["options"]}) for r in (r1, r2, r3)]
    shifts = [r["shift"] for r in (r1, r2, r3)]
    selected_count = 0
    seen_coord_blocks: set[tuple[int, int, int]] = set()
    block_digit_tuples: dict[tuple[int, int, int], list[tuple[int, int, int, int, int, int]]] = defaultdict(list)

    for mu1 in range(3):
        for s_idx in range(5):
            for mu3 in range(3):
                c_part = sc * (mu1 + (tc - s_idx) + mu3) + shifts[0] + shifts[1] + shifts[2]
                for b1 in pos_sets[0]:
                    for b2 in pos_sets[1]:
                        for b3 in pos_sets[2]:
                            a_sum = b1 + b2 + b3
                            for e1 in pos_sets[0]:
                                for e2 in pos_sets[1]:
                                    for e3 in pos_sets[2]:
                                        d_sum = e1 + e2 + e3
                                        tot = c_part + s1 * a_sum + s2 * d_sum
                                        if tot == H:
                                            require(
                                                mu1 + mu3 == s_idx and a_sum == t1 and d_sum == t2,
                                                f"F4 unique decoding violation: (mu1={mu1},s={s_idx},mu3={mu3},A={a_sum},D={d_sum}) sums to H={H}",
                                            )
                                            selected_count += 1
                                            seen_coord_blocks.add((mu1, s_idx, mu3))
                                            block_digit_tuples[(mu1, s_idx, mu3)].append((b1, b2, b3, e1, e2, e3))

    expected_blocks = {(mu1, mu1 + mu3, mu3) for mu1 in range(3) for mu3 in range(3)}
    require(seen_coord_blocks == expected_blocks,
            f"F4 missing trace convolution blocks: got {len(seen_coord_blocks)}, expected 9")
    # Verify all 9 blocks carry identical digit tuple sets
    ref_tuples = sorted(block_digit_tuples[(0, 0, 0)])
    for blk, tups in block_digit_tuples.items():
        require(sorted(tups) == ref_tuples, f"F4 block {blk} digit tuples differ from (0,0,0)")

    # =========================================================================
    # F5 (Part A): Characteristic-0 symbolic alternation over Z[x0..z2]
    # =========================================================================
    # Compute single-level digit polynomial P_level(X, Y, Z) = [v^t1] P1(X,v) P2(Y,v) P3(Z,v)
    def level_poly(target_deg: int) -> dict[tuple[int, int, int], int]:
        by_pos_rows = []
        for r in (r1, r2, r3):
            bp: dict[int, dict[int, int]] = defaultdict(lambda: defaultdict(int))
            for opt in r["options"]:
                bp[opt["pos"]][opt["exp"]] += opt["weight"]
            by_pos_rows.append(bp)
        res: dict[tuple[int, int, int], int] = defaultdict(int)
        for p1, d1 in by_pos_rows[0].items():
            for p2, d2 in by_pos_rows[1].items():
                p3 = target_deg - p1 - p2
                if p3 not in by_pos_rows[2]:
                    continue
                d3 = by_pos_rows[2][p3]
                for a1, w1 in d1.items():
                    for a2, w2 in d2.items():
                        for a3, w3 in d3.items():
                            c = w1 * w2 * w3
                            if c:
                                res[(a1, a2, a3)] += c
        return {k: v for k, v in res.items() if v != 0}

    lp0 = level_poly(t1)
    lp1 = level_poly(t2)
    top_w_prod = r1["top_weight"] * r2["top_weight"] * r3["top_weight"]
    top_exps = (r1["top_exp"], r2["top_exp"], r3["top_exp"])

    # Full 9-variable monomial (x0,x1,x2, y0,y1,y2, z0,z1,z2)
    q_sym: dict[tuple[int, ...], int] = defaultdict(int)
    for (a0, b0, c0), w0 in lp0.items():
        for (a1, b1, c1), w1 in lp1.items():
            cf = w0 * w1 * top_w_prod
            if cf:
                mon = (a0, a1, top_exps[0], b0, b1, top_exps[1], c0, c1, top_exps[2])
                q_sym[mon] += cf
    q_sym = {k: v for k, v in q_sym.items() if v != 0}

    # Alternate over S_3 permuting the 3 labels (x, y, z)
    alt_sym: dict[tuple[int, ...], int] = defaultdict(int)
    perms = [
        ((0, 1, 2), 1),
        ((0, 2, 1), -1),
        ((1, 0, 2), -1),
        ((1, 2, 0), 1),
        ((2, 0, 1), 1),
        ((2, 1, 0), -1),
    ]
    for mon, cf in q_sym.items():
        triples = (mon[0:3], mon[3:6], mon[6:9])
        for perm, sgn in perms:
            pmon = triples[perm[0]] + triples[perm[1]] + triples[perm[2]]
            alt_sym[pmon] += sgn * cf
    alt_sym = {k: v for k, v in alt_sym.items() if v != 0}

    # Build exact V(x0,y0,z0)*V(x1,y1,z1)*V(x2,y2,z2)
    # V(X,Y,Z) = (Y-X)(Z-X)(Z-Y) = Y Z^2 - Y^2 Z - X Z^2 + X^2 Z + X Y^2 - X^2 Y
    v_terms = [
        ((0, 1, 2), 1),
        ((0, 2, 1), -1),
        ((1, 0, 2), -1),
        ((2, 0, 1), 1),
        ((1, 2, 0), 1),
        ((2, 1, 0), -1),
    ]
    vvv_sym: dict[tuple[int, ...], int] = defaultdict(int)
    for (a0, b0, c0), s0 in v_terms:
        for (a1, b1, c1), s1_v in v_terms:
            for (a2, b2, c2), s2_v in v_terms:
                vvv_sym[(a0, a1, a2, b0, b1, b2, c0, c1, c2)] += s0 * s1_v * s2_v
    vvv_sym = {k: v for k, v in vvv_sym.items() if v != 0}
    require(len(vvv_sym) == 216, "Expected 216 monomials in V0*V1*V2")

    # Check alt_sym == c_alt * vvv_sym
    sample_key = next(iter(vvv_sym))
    require(sample_key in alt_sym, "F5 symbolic alternation missing expected V0*V1*V2 monomial")
    require(alt_sym[sample_key] % vvv_sym[sample_key] == 0, "Non-integer alternation ratio")
    c_alt = alt_sym[sample_key] // vvv_sym[sample_key]
    require(c_alt != 0, "F5 symbolic alternation vanished identically")
    expected_alt = {k: c_alt * v for k, v in vvv_sym.items()}
    require(alt_sym == expected_alt, "F5 symbolic alternation != c_alt * V0 * V1 * V2")
    require(3 * c_alt == det_const, f"F5 3*c_alt={3*c_alt} != determinant_constant={det_const}")

    # Verify det_const has ONLY prime factors 2 and 3 (hence unit mod every prime r >= 5)
    rem = abs(det_const)
    require(rem > 0, "det_const must be nonzero")
    while rem % 2 == 0:
        rem //= 2
    while rem % 3 == 0:
        rem //= 3
    require(rem == 1, f"F5 det_const={det_const} is divisible by prime >= 5 (rem={rem})")

    # =========================================================================
    # F5 (Part B): Exhaustive check over F_125^3 (TWO distinct irreducible cubics)
    # + F2 rank<=1 check over all 15,376 nonzero pairs in F_125^x
    # =========================================================================
    f125_cubics = find_irreducible_cubics(5, 2)
    f125_checked_triples = 0
    f125_rank_pairs = 0
    for c_idx, irr in enumerate(f125_cubics):
        F = CubicField(5, irr)
        # Precompute all 125 polynomials R1, R2, R3 and norms/c0
        R1_all = []
        R2_all = []
        R3_all = []
        c0_all = []
        norm_all = []
        for e in F.elems:
            p1, p2, p3 = F.build_row_polys(e, data, H)
            R1_all.append(p1)
            R2_all.append(p2)
            R3_all.append(p3)
            c0_all.append(e[0])
            norm_all.append(F.norm(e))
        # Check F2a, F2b, and rank<=1 implication on all 124^2 nonzero pairs
        nz_indices = [i for i in range(125) if F.elems[i] != (0, 0, 0)]
        require(len(nz_indices) == 124, "Expected 124 nonzero elements in F_125")
        for i in nz_indices:
            n2 = (norm_all[i] * norm_all[i]) % 5
            require(R1_all[i][0] == n2 and n2 != 0, f"F2a field mismatch at idx {i}")
            require(R2_all[i][0] == (c0_all[i] * n2) % 5, f"F2b field mismatch at idx {i}")
        for i in nz_indices:
            r1i, r2i, c0i = R1_all[i][0], R2_all[i][0], c0_all[i]
            for j in nz_indices:
                det2 = (r1i * R2_all[j][0] - r2i * R1_all[j][0]) % 5
                require((det2 == 0) == (c0i == c0_all[j]), f"F2 rank<=1 failure at ({i},{j})")
                f125_rank_pairs += 1

        # Precompute convolution table conv13[i][k][d] = [t^d] (R1(i) * R3(k)) ONLY at degrees d where R2 can be nonzero!
        # Even faster: for fixed (i, k), precompute A[i][k] = [t^(H-d)] R2 -> actually
        # [t^H] (R1(x) R2(y) R3(z)) = sum_{d=0}^H R2(y)[d] * ([t^(H-d)] R1(x) R3(z))
        # Sparse representation of R1, R2, R3!
        nz_r1 = [[(d, v) for d, v in enumerate(p1) if v] for p1 in R1_all]
        nz_r2 = [[(d, v) for d, v in enumerate(p2) if v] for p2 in R2_all]
        nz_r3 = [[(d, v) for d, v in enumerate(p3) if v] for p3 in R3_all]
        # Notice R1 has deg <= 99, R3 has deg <= 85, so R1*R3 has deg <= 184!
        # Thus in R1(x)*R2(y)*R3(z), ONLY terms with d_2 >= 1 contribute to t^185!
        # Wait: verify R1*R3 degree <= 184, AND still include d_2=0 via H - 0 = 185 if ever nonzero!
        # Precompute P13[i][k] as list of (H - deg_sum, coef) for all pairs (i, k) where deg_sum <= H
        # Actually, compute T[i][j][k] = [t^H] R1[i]*R2[j]*R3[k] via sparse inner loop ONLY for first cubic (exhaustive 125^3)
        # and full exhaustive for BOTH cubics if fast! Let's compute M13[i][k] = dense array of len H+1?
        # Even faster: precompute for each (i, k) the sparse dict of [t^d](R1[i]*R3[k]), then dot with nz_r2[j].
        # Wait: even faster! Compute W[j][s] = sum_{d1+d2=s} R1[i]...? No:
        # [t^H] det(R(x),R(y),R(z)) = sum_{perm} sgn(perm) [t^H] R1(p0) R2(p1) R3(p2).
        # Let Q_ijk = [t^H] R1[i] * R2[j] * R3[k].
        # Notice deg(R1) <= 99, deg(R3) <= 85, and we can compute C13[i][k] (125*125 = 15625 pairs, each <= 40*20 = 800 ops -> 12M ops, ~0.8s)!
        # Wait: even faster, R3 only has <= 25 nonzero coeffs! Let's check exact speed:
        # Actually only run exhaustive 125^3 on cubic 0 AND cubic 1 (if run_exhaustive_f125=True).
        if run_exhaustive_f125:
            # Precompute norm of (b - a) for all 125*125 pairs!
            diff_norm = [[0] * 125 for _ in range(125)]
            for i in range(125):
                ei = F.elems[i]
                for j in range(125):
                    diff_norm[i][j] = F.norm(F.sub(F.elems[j], ei))
            det_c_mod5 = det_const % 5

            # Precompute Q_val[i][j][k] = [t^H](R1[i] * R2[j] * R3[k]) mod 5
            # Using M13[i][k] -> only need coefficients at degrees H - d for d in active_d2!
            active_d2 = sorted({d for lst in nz_r2 for d, _ in lst})
            need_13 = {H - d for d in active_d2}
            # Precompute dense Q[i][j][k] as flat array of size 125*125*125? 1.95M ints is ~16MB!
            Q_arr = bytearray(125 * 125 * 125)
            for i in range(125):
                r1_i = nz_r1[i]
                base_i = i * 15625
                for k in range(125):
                    # Compute c13[s] = [t^s](R1[i] * R3[k]) mod 5 only for s in need_13
                    c13 = {}
                    for d1, v1 in r1_i:
                        for d3, v3 in nz_r3[k]:
                            s = d1 + d3
                            if s in need_13:
                                c13[s] = (c13.get(s, 0) + v1 * v3) % 5
                    if not c13:
                        continue
                    # Keep nonzero items as list of (H - s, val) = (d2, val)
                    c13_list = [(H - s, v) for s, v in c13.items() if v]
                    if not c13_list:
                        continue
                    for j in range(125):
                        r2_j = R2_all[j]
                        acc = 0
                        for d2, v13 in c13_list:
                            acc += v13 * r2_j[d2]
                        Q_arr[base_i + j * 125 + k] = acc % 5
            # Now check ALL 125^3 ordered triples!
            for i in range(125):
                bi = i * 15625
                dni = diff_norm[i]
                for j in range(125):
                    bj = j * 15625
                    dnij = dni[j]
                    dnj = diff_norm[j]
                    for k in range(125):
                        bk = k * 15625
                        det_val = (
                            Q_arr[bi + j * 125 + k]
                            - Q_arr[bi + k * 125 + j]
                            - Q_arr[bj + i * 125 + k]
                            + Q_arr[bj + k * 125 + i]
                            + Q_arr[bk + i * 125 + j]
                            - Q_arr[bk + j * 125 + i]
                        ) % 5
                        # N(V(x,y,z)) = N(y-x) * N(z-x) * N(z-y)
                        expected = (det_c_mod5 * dnij * dni[k] * dnj[k]) % 5
                        require(det_val == expected,
                                f"F5 exhaustive F_125 (cubic {c_idx}) mismatch at ({i},{j},{k}): got {det_val}, exp {expected}")
                        f125_checked_triples += 1

    # =========================================================================
    # F5 (Part C): Deterministic multi-field checks over F_343, F_1331, F_2197
    # =========================================================================
    multifield_counts = {}
    for p_prime, sample_n in ((7, 600), (11, 400), (13, 300)):
        irr = find_irreducible_cubics(p_prime, 1)[0]
        F = CubicField(p_prime, irr)
        q_size = F.q
        det_c_modp = det_const % p_prime
        # Deterministic LCG sampling (including zero and repeated labels)
        state = 123456789 + p_prime * 1009
        triples = [(0, 1, 2), (1, 1, 2), (0, 0, 0), (1, 2, 1)]
        while len(triples) < sample_n:
            vals = []
            for _ in range(3):
                state = (1103515245 * state + 12345) % (1 << 31)
                vals.append(state % q_size)
            triples.append((vals[0], vals[1], vals[2]))
        poly_cache: dict[int, tuple[list[int], list[int], list[int]]] = {}

        def get_polys(idx_e: int):
            if idx_e not in poly_cache:
                poly_cache[idx_e] = F.build_row_polys(F.elems[idx_e], data, H)
            return poly_cache[idx_e]

        for i, j, k in triples:
            pi = get_polys(i)
            pj = get_polys(j)
            pk = get_polys(k)
            # Compute [t^H] det(R(x), R(y), R(z)) via cofactor polynomial product
            def prod_tH(a: list[int], b: list[int], c: list[int]) -> int:
                # Convolve a and c first (degrees <= 99, 85), then dot with b
                nz_a = [(d, v) for d, v in enumerate(a) if v]
                nz_c = [(d, v) for d, v in enumerate(c) if v]
                acc = 0
                for da, va in nz_a:
                    for dc, vc in nz_c:
                        db = H - da - dc
                        if 0 <= db <= H:
                            vb = b[db]
                            if vb:
                                acc = (acc + va * vb * vc) % p_prime
                return acc

            det_val = (
                prod_tH(pi[0], pj[1], pk[2])
                - prod_tH(pi[0], pk[1], pj[2])
                - prod_tH(pj[0], pi[1], pk[2])
                + prod_tH(pj[0], pk[1], pi[2])
                + prod_tH(pk[0], pi[1], pj[2])
                - prod_tH(pk[0], pj[1], pi[2])
            ) % p_prime
            ex, ey, ez = F.elems[i], F.elems[j], F.elems[k]
            nv = (F.norm(F.sub(ey, ex)) * F.norm(F.sub(ez, ex)) * F.norm(F.sub(ez, ey))) % p_prime
            expected = (det_c_modp * nv) % p_prime
            require(det_val == expected,
                    f"F5 F_{q_size} mismatch at ({i},{j},{k}): got {det_val}, exp {expected}")
        multifield_counts[f"F_{q_size}"] = len(triples)

    return {
        "wr": "C_103a_LB",
        "status": "PASS",
        "H": H,
        "positions": positions,
        "alpha_0": alpha0,
        "supremum_bound": str(sup_bound),
        "admissible_saving": str(adm_saving),
        "row_degrees": row_max_deg,
        "selected_triples_at_H": selected_count,
        "symbolic_c_alt": c_alt,
        "determinant_constant": det_const,
        "f125_cubics_tested": [list(c) for c in f125_cubics],
        "f125_rank_pairs_checked": f125_rank_pairs,
        "f125_exhaustive_triples_checked": f125_checked_triples,
        "multifield_triples_checked": multifield_counts,
    }


if __name__ == "__main__":
    default_cert = (
        Path(__file__).resolve().parent.parent / "teorth_breaker_j" / "c103a_lb" / "design_186pos_H185.json"
    )
    target = Path(sys.argv[1]) if len(sys.argv) > 1 else default_cert
    res = verify_c103a_lb(target)
    print(res)
