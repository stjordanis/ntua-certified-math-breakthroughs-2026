#!/usr/bin/env python3
"""Standalone Zero-Float, Zero-Assert (`python -O`-immune) Exact Rational Verifier for Wave-15 C_1a Bundles.

Independently checks EVERY leaf of a 14D SuperMuzwSDP B&B proof of C_1a >= Omega over
H_0 = [-1,1]^6 x [0,1] x [-1,1]^7 (exact volume 2^13 = 8192):
  - ZERO Python `assert` statements (every check raises RuntimeError).
  - ZERO floats in certification arithmetic (100% pure Python `int` and `fractions.Fraction`).
  - Strict type & bounds checking on all indices, multipliers, Gram factors, and box coordinates.
  - Positive witness soundness check on AE_1319 for every config used in the bundle.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3] if len(HERE.parents) > 3 else HERE
W9_DIR = REPO / "outputs" / "wave9_20261212" / "c1a_133_push"
sys.path.insert(0, str(HERE))
if W9_DIR.exists():
    sys.path.insert(0, str(W9_DIR))

from exact_fraction_sdp_w15 import make_pure_fraction_sdp  # noqa: E402

CFG_MAP = {
    "slab40": dict(
        name="slab40", cls="base",
        N_f=40, N_nu=39, N_g=40, M_ab=14, d_pars=10, L_pars=24,
        N_kron=0, N_kron_nu=0, P_hoeff=0, P_supp_cov=0,
        R_lift_b=6, R_lift_a=2, M_lift=6, Ng_lift=12, Nf_lift=8, d_pars_lift=0, L_pars_lift=0,
    ),
    "muzw44": dict(
        name="muzw44", cls="super",
        N_f=44, N_nu=43, N_g=44, M_ab=16, d_pars=12, L_pars=28,
        N_kron=0, N_kron_nu=0, P_hoeff=0, P_supp_cov=0,
        R_lift_b=6, R_lift_a=2, M_lift=6, Ng_lift=14, Nf_lift=10, d_pars_lift=0, L_pars_lift=0,
        M_uzw=20, d_wpars=6, L_wpars=14, L_outer=32, use_full_u_block=False, use_cubic_Mk=False,
    ),
    "super56": dict(
        name="super56", cls="super",
        N_f=56, N_nu=55, N_g=56, M_ab=16, d_pars=14, L_pars=34,
        N_kron=0, N_kron_nu=0, P_hoeff=0, P_supp_cov=0,
        R_lift_b=8, R_lift_a=2, M_lift=8, Ng_lift=14, Nf_lift=10, d_pars_lift=0, L_pars_lift=0,
        M_uzw=28, d_wpars=8, L_wpars=20, L_outer=40, use_full_u_block=False, use_cubic_Mk=True,
    ),
    "super60_a6": dict(
        name="super60_a6", cls="super",
        N_f=60, N_nu=59, N_g=60, M_ab=16, d_pars=14, L_pars=36,
        N_kron=0, N_kron_nu=0, P_hoeff=0, P_supp_cov=0,
        R_lift_b=8, R_lift_a=6, M_lift=8, Ng_lift=14, Nf_lift=10, d_pars_lift=0, L_pars_lift=0,
        M_uzw=30, d_wpars=10, L_wpars=20, L_outer=44, use_full_u_block=False, use_cubic_Mk=True,
    ),
    "super60_fullu_a6": dict(
        name="super60_fullu_a6", cls="super",
        N_f=60, N_nu=59, N_g=60, M_ab=16, d_pars=14, L_pars=36,
        N_kron=0, N_kron_nu=0, P_hoeff=0, P_supp_cov=0,
        R_lift_b=8, R_lift_a=6, M_lift=8, Ng_lift=14, Nf_lift=10, d_pars_lift=0, L_pars_lift=0,
        M_uzw=30, d_wpars=10, L_wpars=20, L_outer=44, use_full_u_block=True, use_cubic_Mk=True,
    ),
}


def fail(msg: str) -> None:
    raise RuntimeError(f"C1A_VERIFICATION_FAILED: {msg}")


def is_strict_int(x) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def parse_exact_rat(s) -> Fraction:
    if not isinstance(s, str):
        fail(f"Non-string rational bound: {s!r}")
    if "." in s or "e" in s or "E" in s:
        fail(f"Float notation forbidden in exact rational bound: {s!r}")
    return Fraction(s)


def verify_exact_14d_cover(leaves: list):
    if not isinstance(leaves, list) or len(leaves) == 0:
        fail("Empty or invalid leaves list")
    boxes = []
    vol = Fraction(0)
    for idx, c in enumerate(leaves):
        if not isinstance(c, dict):
            fail(f"Leaf {idx} is not a dict")
        ab = c.get("a_box")
        bb = c.get("b_box")
        if not isinstance(ab, dict) or not isinstance(bb, dict):
            fail(f"Leaf {idx} missing a_box/b_box")
        if set(ab.keys()) != {str(r) for r in range(1, 7)}:
            fail(f"Leaf {idx} invalid a_box keys: {sorted(ab.keys())}")
        if set(bb.keys()) != {str(r) for r in range(1, 9)}:
            fail(f"Leaf {idx} invalid b_box keys: {sorted(bb.keys())}")
        coords = []
        v = Fraction(1)
        for r in range(1, 7):
            pair = ab[str(r)]
            if not isinstance(pair, list) or len(pair) != 2:
                fail(f"Leaf {idx} malformed a_{r}: {pair!r}")
            L, U = parse_exact_rat(pair[0]), parse_exact_rat(pair[1])
            if not (Fraction(-1) <= L < U <= Fraction(1)):
                fail(f"Leaf {idx} a_{r} out of [-1,1]: [{L},{U}]")
            coords.append((L, U))
            v *= (U - L)
        for r in range(1, 9):
            pair = bb[str(r)]
            if not isinstance(pair, list) or len(pair) != 2:
                fail(f"Leaf {idx} malformed b_{r}: {pair!r}")
            L, U = parse_exact_rat(pair[0]), parse_exact_rat(pair[1])
            lo_dom = Fraction(0) if r == 1 else Fraction(-1)
            if not (lo_dom <= L < U <= Fraction(1)):
                fail(f"Leaf {idx} b_{r} out of [{lo_dom},1]: [{L},{U}]")
            coords.append((L, U))
            v *= (U - L)
        boxes.append(coords)
        vol += v

    if vol != Fraction(8192):
        fail(f"14D cover volume mismatch: {vol} != 8192")
    n = len(boxes)
    for i in range(n):
        bi = boxes[i]
        for j in range(i + 1, n):
            bj = boxes[j]
            disj = False
            for d in range(14):
                if bi[d][1] <= bj[d][0] or bj[d][1] <= bi[d][0]:
                    disj = True
                    break
            if not disj:
                fail(f"Non-disjoint 14D overlap between leaf {i} and leaf {j}")
    return n, str(vol), 0


def verify_single_leaf_exact(args):
    idx, leaf, omega_str = args
    t0 = time.time()
    omega_frac = parse_exact_rat(omega_str)
    a_box = {int(k): (parse_exact_rat(v[0]), parse_exact_rat(v[1])) for k, v in leaf["a_box"].items()}
    b_box = {int(k): (parse_exact_rat(v[0]), parse_exact_rat(v[1])) for k, v in leaf["b_box"].items()}
    cfg_name = leaf.get("cfg")
    if cfg_name not in CFG_MAP:
        fail(f"Leaf {idx} unknown cfg {cfg_name!r}")
    sdp = make_pure_fraction_sdp(omega_frac, a_box, b_box, CFG_MAP[cfg_name])

    p = sdp.n_vars
    D_rat = leaf.get("D_rat")
    if not is_strict_int(D_rat) or D_rat <= 0:
        fail(f"Leaf {idx} invalid D_rat {D_rat!r}")
    D2 = Fraction(D_rat * D_rat)

    L_exact = [b[0] for b in sdp.var_bounds]
    U_exact = [b[1] for b in sdp.var_bounds]
    for r in range(1, 7):
        if L_exact[sdp.v1[sdp.id_a(r)]] != a_box[r][0] or U_exact[sdp.v1[sdp.id_a(r)]] != a_box[r][1]:
            fail(f"Leaf {idx} a_{r} bound mismatch in SDP")
    for r in range(1, 9):
        if L_exact[sdp.v1[sdp.id_b(r)]] != b_box[r][0] or U_exact[sdp.v1[sdp.id_b(r)]] != b_box[r][1]:
            fail(f"Leaf {idx} b_{r} bound mismatch in SDP")

    r_num = [Fraction(0)] * p
    c0_num = Fraction(0)

    active_blocks = leaf.get("active_blocks")
    if not isinstance(active_blocks, list):
        fail(f"Leaf {idx} invalid active_blocks")
    seen_bidx = set()
    for blk in active_blocks:
        if not isinstance(blk, dict):
            fail(f"Leaf {idx} malformed block entry")
        b_idx = blk.get("b_idx")
        if not is_strict_int(b_idx) or not (0 <= b_idx < len(sdp.blocks)):
            fail(f"Leaf {idx} out-of-range b_idx {b_idx!r}")
        if b_idx in seen_bidx:
            fail(f"Leaf {idx} duplicate b_idx {b_idx}")
        seen_bidx.add(b_idx)
        nm_chk, dim_chk, c0, cv = sdp.blocks[b_idx]
        if nm_chk != blk.get("name") or not is_strict_int(blk.get("dim")) or dim_chk != blk["dim"]:
            fail(f"Leaf {idx} block mismatch b_idx={b_idx}: expected ({nm_chk},{dim_chk})")
        U_int = blk.get("U_int")
        if not isinstance(U_int, list) or len(U_int) != dim_chk:
            fail(f"Leaf {idx} block {b_idx} U_int row count != {dim_chk}")
        if dim_chk == 0:
            fail(f"Leaf {idx} block {b_idx} zero dim")
        rank = len(U_int[0]) if isinstance(U_int[0], list) else -1
        if rank <= 0:
            fail(f"Leaf {idx} block {b_idx} invalid U_int rank {rank}")
        for row in U_int:
            if not isinstance(row, list) or len(row) != rank or any(not is_strict_int(x) for x in row):
                fail(f"Leaf {idx} block {b_idx} non-integer or ragged U_int")

        dot_cache = {}
        def udot(i, j):
            key = (i, j) if i >= j else (j, i)
            val = dot_cache.get(key)
            if val is None:
                ui, uj = U_int[i], U_int[j]
                s = 0
                for k in range(rank):
                    s += ui[k] * uj[k]
                dot_cache[key] = s
                val = s
            return val

        for (i, j), cval in c0.items():
            w = 1 if i == j else 2
            c0_num += (w * udot(i, j)) * cval
        for v, d in cv.items():
            acc = Fraction(0)
            for (i, j), cval in d.items():
                w = 1 if i == j else 2
                acc += (w * udot(i, j)) * cval
            r_num[v] += acc

    obj_num = c0_num

    def check_nz_pairs(raw_list, max_idx, label):
        if not isinstance(raw_list, list):
            fail(f"Leaf {idx} {label} not a list")
        seen = set()
        out = []
        for item in raw_list:
            if not isinstance(item, list) or len(item) != 2:
                fail(f"Leaf {idx} malformed {label} entry {item!r}")
            k, val = item
            if not is_strict_int(k) or not (0 <= k < max_idx):
                fail(f"Leaf {idx} {label} index out of range: {k!r}")
            if k in seen:
                fail(f"Leaf {idx} duplicate {label} index {k}")
            seen.add(k)
            if not is_strict_int(val) or val < 0:
                fail(f"Leaf {idx} {label} negative or non-int multiplier: {val!r}")
            out.append((k, val))
        return out

    for v, lval in check_nz_pairs(leaf.get("lam_l_nz"), p, "lam_l_nz"):
        r_num[v] += lval
        obj_num -= L_exact[v] * lval
    for v, uval in check_nz_pairs(leaf.get("lam_u_nz"), p, "lam_u_nz"):
        r_num[v] -= uval
        obj_num += U_exact[v] * uval
    for idx_c, mval in check_nz_pairs(leaf.get("mu_nz"), len(sdp.lin_cuts), "mu_nz"):
        terms, rhs = sdp.lin_cuts[idx_c]
        obj_num -= rhs * mval
        for v, w in terms:
            r_num[v] += w * mval

    absorb_num = Fraction(0)
    for v in range(p):
        rv = r_num[v]
        if rv > 0:
            absorb_num += U_exact[v] * rv
        elif rv < 0:
            absorb_num += L_exact[v] * rv

    farkas_exact = (obj_num + absorb_num) / D2
    if not (farkas_exact < 0):
        fail(f"EXACT RATIONAL FARKAS FAILED leaf {idx} ({leaf.get('kind')}): {float(farkas_exact):.6e}")

    return {
        "idx": idx,
        "node_id": leaf.get("node_id"),
        "kind": leaf.get("kind"),
        "cfg": cfg_name,
        "n_active_blocks": len(active_blocks),
        "farkas_exact_float": float(farkas_exact),
        "farkas_exact_str": f"{farkas_exact.numerator}/{farkas_exact.denominator}",
        "passed": True,
        "sec": round(time.time() - t0, 3),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cert_path")
    ap.add_argument("--expected-omega", default="")
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--out-json", default="")
    ap.add_argument("--skip-ae-control", action="store_true")
    args = ap.parse_args()

    t0 = time.time()
    cert_path = Path(args.cert_path).resolve()
    cert_sha = hashlib.sha256(cert_path.read_bytes()).hexdigest()
    with gzip.open(cert_path, "rt", encoding="utf-8") as f:
        data = json.load(f)

    leaves = data.get("leaves")
    omega_str = data.get("target_omega")
    omega_frac = parse_exact_rat(omega_str)
    if args.expected_omega and omega_frac != parse_exact_rat(args.expected_omega):
        fail(f"target_omega mismatch: cert={omega_str} vs expected={args.expected_omega}")

    n_leaves, vol_str, overlaps = verify_exact_14d_cover(leaves)
    print(f"EXACT 14D COVER PASS: leaves={n_leaves}, exact_vol={vol_str}==8192, overlaps={overlaps}", flush=True)

    jobs = [(i, leaves[i], omega_str) for i in range(n_leaves)]
    results = []
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        for res in ex.map(verify_single_leaf_exact, jobs):
            results.append(res)
            if len(results) % 25 == 0 or len(results) == n_leaves:
                worst = max(r["farkas_exact_float"] for r in results)
                print(f"  Verified {len(results)}/{n_leaves} leaves in EXACT Fraction (worst={worst:.3e}) [{time.time()-t0:.1f}s]", flush=True)

    worst_leaf = max(results, key=lambda r: r["farkas_exact_float"])
    cfgs_used = sorted({r["cfg"] for r in results})

    ae_controls = {}
    if not args.skip_ae_control:
        import solve_c1a_1402_super_bnb as sb
        from fourier_master3body_v3 import compute_step_moments
        sb.CFG_MAP.update(CFG_MAP)
        ae_path = REPO / "outputs" / "quick_wins_20261212" / "colab_alphaevolve" / "ae_c1a_init.json"
        ae = json.loads(ae_path.read_text(encoding="utf-8"))
        ae_vals = ae["heights"] if isinstance(ae, dict) else ae
        M_ae, a_ae, b_ae = compute_step_moments(ae_vals, K_max=160)
        for cn in cfgs_used:
            s_ae = sb.make_sdp(
                Fraction(M_ae + 1e-4).limit_denominator(10**6),
                {r: (Fraction(-1), Fraction(1)) for r in range(1, 7)},
                {r: (Fraction(0) if r == 1 else Fraction(-1), Fraction(1)) for r in range(1, 9)},
                cn,
            )
            me, wb = s_ae.check_witness_soundness(a_ae, b_ae, f"AE_1319_{cn}")
            ae_controls[cn] = {"min_eig": me, "worst_block": wb, "passed": True}

    out = {
        "verifier": "Wave-15 Standalone Zero-Float Zero-Assert Python Fraction Verifier",
        "cert_file": cert_path.name,
        "cert_sha256": cert_sha,
        "target_omega": omega_str,
        "certified_theorem": f"C_1a >= {omega_str} = {float(omega_frac):.10f}",
        "dim_cover": 14,
        "n_leaves": n_leaves,
        "cfgs_used": cfgs_used,
        "exact_14d_volume": vol_str,
        "pairwise_overlaps": overlaps,
        "all_leaves_exact_rational_farkas_negative": True,
        "worst_exact_farkas_float": worst_leaf["farkas_exact_float"],
        "worst_exact_farkas_leaf_idx": worst_leaf["idx"],
        "worst_exact_farkas_str": worst_leaf["farkas_exact_str"],
        "ae1319_positive_controls": ae_controls,
        "elapsed_sec": round(time.time() - t0, 2),
    }
    if args.out_json:
        Path(args.out_json).write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"VERIFIED_C1A_ZERO_FLOAT_EXACT: C_1a >= {omega_str} ({float(omega_frac):.6f}) | {n_leaves}/{n_leaves} leaves | worst={worst_leaf['farkas_exact_float']:.3e} | elapsed={out['elapsed_sec']}s", flush=True)


if __name__ == "__main__":
    main()
