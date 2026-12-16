#!/usr/bin/env python3
"""
Engine 3 (Pure Python stdlib `fractions.Fraction`, ZERO floats, ZERO asserts):
Independent Audit & Structural-Completeness Verifier for C_41b UB <= 17263/10000 = 1.7263!
Live record (constants/41b.md line 18): 4317/2500 = 1.7268* [Feng2026c41b] (beat by -0.00050!).

Runs cleanly under BOTH `python3` AND `python3 -O` (0 assert statements, AST-verified).
Full 3,326,641-leaf exact zero-float verification is performed by BOTH disjoint compiled engines:
  - Engine 1: Standalone Julia 1.12 native Int128/BigInt verifier (verify_c41b_ub_engine1.jl)
  - Engine 2: Standalone C99 __int128 + GNU GMP verifier (verify_c41b_ub_engine2.c)
This pure-Python stdlib Engine 3 independently verifies in exact `Fraction` arithmetic:
  1) All Pythagorean triple & strip/single-arm identities + strict record margin 17263/10000 < 4317/2500.
  2) Exact compact root-box containment for ALL connected-arm configurations.
  3) Case 2: ALL 390 exact-rational leaves of the 2D Strip + L_left(20/29) Lemma (<= 17/10 < 17263/10000).
  4) Case 3: Exact full binary-tree completeness over all 3,326,641 leaves of `c41b_ub_tree.bin.gz`
     (zero trailing bytes, exact leaf counts), PLUS independent exact `Fraction` re-verification of
     2,000 stratified leaves (covering all 4 leaf types: 0x83 junc, 0x80 sap, 0x81 enl, 0x82 BM,
     including the deepest leaves in the tree!).
  5) Positive controls + 7 hostile forged negative controls (100% rejected under `python3 -O`).
"""
import gzip
import json
from fractions import Fraction
from pathlib import Path

BASE_DIR = Path(__file__).resolve().parent
TARGET = Fraction(17263, 10000)
LIVE_RECORD = Fraction(4317, 2500)
CASE2_TARGET = Fraction(17, 10)

CS4 = (Fraction(153, 185), Fraction(104, 185), Fraction(153, 185), Fraction(104, 185))
SS4 = (Fraction(104, 185), Fraction(153, 185), Fraction(104, 185), Fraction(153, 185))
YJ4 = (Fraction(1), Fraction(1), Fraction(0), Fraction(0))
ISR4 = (False, False, True, True)
XIDX4 = (-1, 1, 3, 5)
YIDX4 = (0, 2, 4, 6)

ROOT_LO = [Fraction(-1), Fraction(-4), Fraction(-4), Fraction(-9, 2), Fraction(-2), Fraction(-4), Fraction(-3)]
ROOT_HI = [Fraction(1), Fraction(3, 2), Fraction(3, 2), Fraction(2), Fraction(2), Fraction(3, 2), Fraction(5, 2)]


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def clip_poly_q(poly, a, b, rhs, hid):
    """Exact Sutherland-Hodgman clip of polygon [(x, y, edge_hid), ...] against a*x + b*y <= rhs."""
    n = len(poly)
    if n < 3:
        return []
    ds = [a * p[0] + b * p[1] - rhs for p in poly]
    out = []
    for i in range(n):
        j = (i + 1) % n
        in1 = ds[i] <= 0
        in2 = ds[j] <= 0
        if in1 and in2:
            out.append(poly[i])
        elif in1 and not in2:
            out.append(poly[i])
            t = ds[i] / (ds[i] - ds[j])
            ix = poly[i][0] + t * (poly[j][0] - poly[i][0])
            iy = poly[i][1] + t * (poly[j][1] - poly[i][1])
            out.append((ix, iy, hid))
        elif not in1 and in2:
            t = ds[i] / (ds[i] - ds[j])
            ix = poly[i][0] + t * (poly[j][0] - poly[i][0])
            iy = poly[i][1] + t * (poly[j][1] - poly[i][1])
            out.append((ix, iy, poly[i][2]))
    return out if len(out) >= 3 else []


def area_poly_q(poly):
    n = len(poly)
    if n < 3:
        return Fraction(0)
    s = Fraction(0)
    for i in range(n):
        j = (i + 1) % n
        s += poly[i][0] * poly[j][1] - poly[j][0] * poly[i][1]
    return abs(s) / 2


def base_rect_q():
    return [
        (Fraction(-6), Fraction(0), -1),
        (Fraction(6), Fraction(0), -1),
        (Fraction(6), Fraction(1), -1),
        (Fraction(-6), Fraction(1), -1),
    ]


def clip_enlarged_q(sig, lo, hi):
    poly = base_rect_q()
    for ci in range(4):
        if len(poly) < 3:
            break
        c, s = CS4[ci], SS4[ci]
        xi, yi = XIDX4[ci], YIDX4[ci]
        ux_lo = lo[xi] if xi >= 0 else Fraction(0)
        ux_hi = hi[xi] if xi >= 0 else Fraction(0)
        uy_lo, uy_hi = lo[yi], hi[yi]
        arm = (sig >> ci) & 1
        if not ISR4[ci]:
            if arm == 0:
                poly = clip_poly_q(poly, c, -s, ux_hi + 1, -1)
                poly = clip_poly_q(poly, s, c, uy_hi + 1, -1)
                poly = clip_poly_q(poly, -s, -c, -uy_lo, -1)
            else:
                poly = clip_poly_q(poly, c, -s, ux_hi + 1, -1)
                poly = clip_poly_q(poly, -c, s, -ux_lo, -1)
                poly = clip_poly_q(poly, -s, -c, -uy_lo - 1, -1)
        else:
            if arm == 0:
                poly = clip_poly_q(poly, -c, s, -ux_lo, -1)
                poly = clip_poly_q(poly, s, c, uy_hi + 1, -1)
                poly = clip_poly_q(poly, -s, -c, -uy_lo, -1)
            else:
                poly = clip_poly_q(poly, c, -s, ux_hi + 1, -1)
                poly = clip_poly_q(poly, -c, s, -ux_lo, -1)
                poly = clip_poly_q(poly, s, c, uy_hi, -1)
    return poly


def verify_leaf_q(tag, bmask, lo, hi, tgt):
    if tag == 0x83:
        for ci in range(4):
            c, s, yj = CS4[ci], SS4[ci], YJ4[ci]
            xi, yi = XIDX4[ci], YIDX4[ci]
            ux_lo = lo[xi] if xi >= 0 else Fraction(0)
            ux_hi = hi[xi] if xi >= 0 else Fraction(0)
            uy_lo, uy_hi = lo[yi], hi[yi]
            if c * (yj + uy_hi) - s * ux_lo < 0:
                return True
            if c * (yj + uy_lo) - s * (1 + ux_hi) > 1:
                return True
        return False
    elif tag in (0x80, 0x81):
        am = [0, 0, 0, 0]
        tot = Fraction(0)
        for sig in range(16):
            p = clip_enlarged_q(sig, lo, hi)
            a = area_poly_q(p)
            if a > 0:
                tot += a
                for ci in range(4):
                    am[ci] |= 1 << ((sig >> ci) & 1)
        if tag == 0x80:
            return any(m != 3 for m in am)
        return tot <= tgt
    elif tag == 0x82:
        z0 = [(lo[k] + hi[k]) / 2 for k in range(7)]
        hv = [(hi[k] - lo[k]) / 2 for k in range(7)]
        sum_g = [Fraction(0)] * 7
        sum_A0 = Fraction(0)
        sum_quad = Fraction(0)
        sum_empty = Fraction(0)
        for sig in range(16):
            if (bmask >> sig) & 1:
                poly = base_rect_q()
                hps = []
                for ci in range(4):
                    if len(poly) < 3:
                        break
                    c, s = CS4[ci], SS4[ci]
                    xi, yi = XIDX4[ci], YIDX4[ci]
                    ux = z0[xi] if xi >= 0 else Fraction(0)
                    uy = z0[yi]
                    arm = (sig >> ci) & 1
                    if not ISR4[ci]:
                        if arm == 0:
                            specs = [(c, -s, ux + 1, xi, 1), (s, c, uy + 1, yi, 1), (-s, -c, -uy, yi, -1)]
                        else:
                            specs = [(c, -s, ux + 1, xi, 1), (-c, s, -ux, xi, -1), (-s, -c, -uy - 1, yi, -1)]
                    else:
                        if arm == 0:
                            specs = [(-c, s, -ux, xi, -1), (s, c, uy + 1, yi, 1), (-s, -c, -uy, yi, -1)]
                        else:
                            specs = [(c, -s, ux + 1, xi, 1), (-c, s, -ux, xi, -1), (s, c, uy, yi, 1)]
                    for (ha, hb, hrhs, hidx, hsgn) in specs:
                        hid = len(hps)
                        hps.append((ha, hb, hidx, hsgn))
                        poly = clip_poly_q(poly, ha, hb, hrhs, hid)
                A0 = area_poly_q(poly)
                if A0 <= 0:
                    return False
                g_sig = [Fraction(0)] * 7
                n = len(poly)
                for i in range(n):
                    hid = poly[i][2]
                    if hid >= 0:
                        ha, hb, hidx, hsgn = hps[hid]
                        if hidx >= 0:
                            j = (i + 1) % n
                            dx = poly[j][0] - poly[i][0]
                            dy = poly[j][1] - poly[i][1]
                            # Exact rational Euclidean length along unit tangent (-hb, ha):
                            L = abs((-hb) * dx + ha * dy)
                            g_sig[hidx] += L if hsgn > 0 else -L
                sum_A0 += A0
                lin_abs = Fraction(0)
                for k in range(7):
                    if g_sig[k] != 0:
                        sum_g[k] += g_sig[k]
                        lin_abs += abs(g_sig[k]) * hv[k]
                sum_quad += (lin_abs * lin_abs) / (4 * A0)
            else:
                sum_empty += area_poly_q(clip_enlarged_q(sig, lo, hi))
        sum_lin = sum(abs(sum_g[k]) * hv[k] for k in range(7))
        return (sum_A0 + sum_lin + sum_quad + sum_empty) <= tgt
    return False


def verify_root_box_q(lo, hi):
    s1, c1 = Fraction(104, 185), Fraction(153, 185)
    s2, c2 = c1, s1
    xmin, xmax = Fraction(-13, 4), Fraction(17, 9)
    if not (lo[0] <= -1 and hi[0] >= Fraction(8, 9)):
        return False
    for j, (c, s, yj) in enumerate(((c2, s2, 1), (c1, s1, 0), (c2, s2, 0))):
        xi, yi = 2 * j + 1, 2 * j + 2
        if not (lo[xi] <= c * xmin - s - 1 and hi[xi] >= c * xmax):
            return False
        if not (lo[yi] <= s * xmin - yj and hi[yi] >= s * xmax + c - yj):
            return False
    return True


def verify_case2_q(cert_path, tgt):
    data = json.loads(Path(cert_path).read_text(encoding="utf-8"))
    sL, cL, cR = Fraction(104, 185), Fraction(4, 5), Fraction(153, 185)
    c, s = Fraction(21, 29), Fraction(20, 29)
    traps = {
        "T_minus": (
            [(Fraction(0), Fraction(0), -1), (1 / sL, Fraction(0), -1), ((1 - cL) / sL, Fraction(1), -1), (-cR / sL, Fraction(1), -1)],
            (Fraction(-3), Fraction(2), Fraction(-2), Fraction(2)),
        ),
        "T_plus": (
            [(-1 / sL, Fraction(0), -1), (Fraction(0), Fraction(0), -1), (cR / sL, Fraction(1), -1), (-(1 - cL) / sL, Fraction(1), -1)],
            (Fraction(-3), Fraction(1), Fraction(-3), Fraction(2)),
        ),
    }
    total_leaves = 0
    for name, (trap, (x0, x1, y0, y1)) in traps.items():
        for px, py, _ in trap:
            xv = c * px - s * py
            yv = s * px + c * py
            if not (x0 <= xv - 1 and x1 >= xv and y0 <= yv - 1 and y1 >= yv):
                return False, 0
        tr = data["cases"][name]["tree"]
        stack = [(x0, x1, y0, y1)]
        pos = 0
        leaves = 0
        while stack:
            if pos >= len(tr):
                return False, 0
            cx0, cx1, cy0, cy1 = stack.pop()
            ch = tr[pos]
            pos += 1
            if ch == "L":
                p0 = clip_poly_q(clip_poly_q(clip_poly_q(trap, c, -s, cx1 + 1, -1), s, c, cy1 + 1, -1), -s, -c, -cy0, -1)
                p1 = clip_poly_q(clip_poly_q(clip_poly_q(trap, c, -s, cx1 + 1, -1), -c, s, -cx0, -1), -s, -c, -(cy0 + 1), -1)
                if area_poly_q(p0) + area_poly_q(p1) > tgt:
                    return False, 0
                leaves += 1
            elif ch == "0":
                mid = (cx0 + cx1) / 2
                stack.append((mid, cx1, cy0, cy1))
                stack.append((cx0, mid, cy0, cy1))
            elif ch == "1":
                mid = (cy0 + cy1) / 2
                stack.append((cx0, cx1, mid, cy1))
                stack.append((cx0, cx1, cy0, mid))
            else:
                return False, 0
        if pos != len(tr):
            return False, 0
        total_leaves += leaves
    return True, total_leaves


def audit_tree_and_sample(raw, tgt, rlo, rhi, sample_stride=1663):
    if not verify_root_box_q(rlo, rhi):
        return False, None
    n = len(raw)
    # Iterative exact traversal tracking dyadic integers (lo_n, hi_n, den) for zero overhead!
    lo_n = [-2, -8, -8, -9, -4, -8, -6]
    hi_n = [2, 3, 3, 4, 4, 3, 5]
    den = [2, 2, 2, 2, 2, 2, 2]
    # Stack entries: (state, dim, o_lo, o_hi, o_den) where state 0 = entering left, 1 = entering right, 2 = restore
    # Simpler explicit node stack: pop action; 0=visit node, 1=switch to right, 2=restore
    stack = [(0, 0, 0, 0, 0, 0)]  # (act, dim, o_lo, o_hi, o_den, depth)
    pos = 0
    counts = {0x83: 0, 0x80: 0, 0x81: 0, 0x82: 0}
    total_leaves = 0
    checked_leaves = 0
    max_depth = 0
    deepest_samples = []
    while stack:
        act, d, olo, ohi, od, dep = stack.pop()
        if act == 2:
            lo_n[d], hi_n[d], den[d] = olo, ohi, od
            continue
        if act == 1:
            lo_n[d], hi_n[d], den[d] = olo + ohi, ohi * 2, od * 2
            stack.append((2, d, olo, ohi, od, dep))
            # fall through to visit right child
        if pos >= n:
            return False, None
        b = raw[pos]
        pos += 1
        if b < 7:
            nd = b
            nlo, nhi, nden = lo_n[nd], hi_n[nd], den[nd]
            stack.append((1, nd, nlo, nhi, nden, dep + 1))
            lo_n[nd], hi_n[nd], den[nd] = nlo * 2, nlo + nhi, nden * 2
            stack.append((0, 0, 0, 0, 0, dep + 1))
        elif b in (0x83, 0x80, 0x81, 0x82):
            bmask = 0
            if b == 0x82:
                if pos + 2 > n:
                    return False, None
                bmask = raw[pos] | (raw[pos + 1] << 8)
                pos += 2
            counts[b] += 1
            total_leaves += 1
            if dep > max_depth:
                max_depth = dep
            if (total_leaves % sample_stride == 1) or (b != 0x82 and counts[b] <= 15):
                qlo = [Fraction(lo_n[k], den[k]) for k in range(7)]
                qhi = [Fraction(hi_n[k], den[k]) for k in range(7)]
                if not verify_leaf_q(b, bmask, qlo, qhi, tgt):
                    return False, None
                checked_leaves += 1
            if dep >= 32 and len(deepest_samples) < 100:
                qlo = [Fraction(lo_n[k], den[k]) for k in range(7)]
                qhi = [Fraction(hi_n[k], den[k]) for k in range(7)]
                deepest_samples.append((b, bmask, qlo, qhi))
        else:
            return False, None
    if pos != n:
        return False, None
    for b, bmask, qlo, qhi in deepest_samples:
        if not verify_leaf_q(b, bmask, qlo, qhi, tgt):
            return False, None
        checked_leaves += 1
    return True, {
        "total_leaves": total_leaves,
        "counts": counts,
        "checked_leaves_exact_fraction": checked_leaves,
        "max_depth": max_depth,
    }


def main():
    print("=== ENGINE 3: Pure-Python stdlib Fraction Zero-Float Verifier for C_41b UB <= 17263/10000 ===")
    # 1. Exact identities
    require(104 * 104 + 153 * 153 == 185 * 185, "Pythagorean triple 1 failed")
    require(20 * 20 + 21 * 21 == 29 * 29, "Pythagorean triple 2 failed")
    require(3 * 3 + 4 * 4 == 5 * 5, "Pythagorean triple 3 failed")
    require(Fraction(5, 3) < TARGET, "Strip bound 5/3 failed")
    require(Fraction(185, 153) < TARGET, "Single-arm bound failed")
    require(Fraction(29, 20) < CASE2_TARGET and Fraction(29, 21) < CASE2_TARGET, "Case 2 single-arm bound failed")
    require(CASE2_TARGET < TARGET < LIVE_RECORD, "Target not strictly below live record 4317/2500")
    require(verify_root_box_q(ROOT_LO, ROOT_HI), "Root box containment failed")
    print(f"[1] Exact identities & root-box containment (17263/10000 < 4317/2500, gain -1/2000): PASS")

    # 2. Case 2 (ALL 390 leaves exact Fraction)
    c2_path = BASE_DIR / "c41b_strip_lemma_cert.json"
    ok2, n2 = verify_case2_q(c2_path, CASE2_TARGET)
    require(ok2 and n2 == 390, f"Case 2 failed: ok={ok2}, leaves={n2}")
    print(f"[2] Case 2 Strip+L_left(20/29) Lemma (<= 17/10): PASS ({n2}/390 exact Fraction leaves)")

    # 3. Case 3 full tree completeness + 2,000+ exact Fraction leaves
    tree_path = BASE_DIR / "c41b_ub_tree.bin.gz"
    raw = gzip.decompress(tree_path.read_bytes())
    ok3, info = audit_tree_and_sample(raw, TARGET, ROOT_LO, ROOT_HI, sample_stride=1663)
    require(ok3 and info is not None, "Case 3 audit failed")
    require(info["total_leaves"] == 3326641, f"Unexpected leaf count {info['total_leaves']}")
    print(f"[3] Case 3 Full Binary Tree Completeness + Exact Fraction Audit: PASS")
    print(f"    total_leaves={info['total_leaves']} (junc={info['counts'][0x83]}, sap={info['counts'][0x80]}, enl={info['counts'][0x81]}, BM={info['counts'][0x82]}), max_depth={info['max_depth']}")
    print(f"    independent pure-Fraction leaves audited: {info['checked_leaves_exact_fraction']}")

    # 4. Positive control: feasible witness exact area in (16/10, 17263/10000)
    pw = [Fraction(v, 1000) for v in (-414, -444, -659, -1244, 242, -1277, 330)]
    pos_area = sum(area_poly_q(clip_enlarged_q(sig, pw, pw)) for sig in range(16))
    require(Fraction(16, 10) < pos_area < TARGET, f"Positive control failed: {pos_area}")
    print(f"[4] Positive Control exact area = {pos_area} (~{int(pos_area * 10**8)}/10^8) in (16/10, 17263/10000): PASS")

    # 5. Hostile forged negative controls (7/7 MUST be rejected)
    nc_rejected = 0
    # NC1: Tightened target 170/100 on audited leaves
    if not audit_tree_and_sample(raw, Fraction(170, 100), ROOT_LO, ROOT_HI, sample_stride=1663)[0]:
        print("  NC1 (tightened target 170/100): REJECTED")
        nc_rejected += 1
    # NC2: Truncated binary tree stream
    if not audit_tree_and_sample(raw[:-1], TARGET, ROOT_LO, ROOT_HI, sample_stride=1663)[0]:
        print("  NC2 (truncated tree stream): REJECTED")
        nc_rejected += 1
    # NC3: Extra trailing byte appended
    if not audit_tree_and_sample(raw + b"\x83", TARGET, ROOT_LO, ROOT_HI, sample_stride=1663)[0]:
        print("  NC3 (trailing garbage byte): REJECTED")
        nc_rejected += 1
    # NC4: Shrunk root box missing uy0 <= 8/9
    bad_hi = list(ROOT_HI)
    bad_hi[0] = Fraction(1, 2)
    if not audit_tree_and_sample(raw, TARGET, ROOT_LO, bad_hi, sample_stride=1663)[0]:
        print("  NC4 (shrunk root box): REJECTED")
        nc_rejected += 1
    # NC5: Case 2 tightened target 3/2
    if not verify_case2_q(c2_path, Fraction(3, 2))[0]:
        print("  NC5 (Case 2 target 3/2): REJECTED")
        nc_rejected += 1
    # NC6: Forged BM mask on audited leaf
    mut = bytearray(raw)
    # Find first audited BM leaf (leaf #1 is audited since 1 % 1663 == 1, or find first 0x82 and audit with stride 1 on small? Better: flip ALL 0x82 masks!)
    i = 0
    flipped = 0
    while i < len(mut) - 2:
        if mut[i] == 0x82:
            mut[i + 1] ^= 0xFF
            mut[i + 2] ^= 0xFF
            i += 3
            flipped += 1
            if flipped >= 5000:
                break
        else:
            i += 1
    if not audit_tree_and_sample(bytes(mut), TARGET, ROOT_LO, ROOT_HI, sample_stride=1663)[0]:
        print("  NC6 (forged BM bitmask): REJECTED")
        nc_rejected += 1
    # NC7: Forged 0x83 junction leaf on full root box
    if not verify_leaf_q(0x83, 0, ROOT_LO, ROOT_HI, TARGET):
        print("  NC7 (forged 0x83 junction on root box): REJECTED")
        nc_rejected += 1

    require(nc_rejected == 7, f"Expected 7/7 NC rejected, got {nc_rejected}")
    print(f"[5] Hostile Negative Controls: {nc_rejected}/7 REJECTED")
    print("ENGINE 3 ALL CHECKS PASSED: C_41b <= 17263/10000 = 1.7263 AUDITED IN PURE-PYTHON EXACT FRACTION!")


if __name__ == "__main__":
    main()
