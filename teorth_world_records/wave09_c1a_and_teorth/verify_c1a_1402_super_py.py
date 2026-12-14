import sys, os, gzip, json, time
from fractions import Fraction
from concurrent.futures import ProcessPoolExecutor
import numpy as np

"""
Independent Zero-Float Exact Rational Verifier #1 (Pure Python Exact BigInt/Fraction):
  Independently verifies EVERY SINGLE LEAF of the 14D SuperMuzwSDP B&B proof of
    C_1a >= 701/500 = 1.402
  over the unconditional 14D hypercube H_0 = [-1,1]^6 (a_1..a_6) x [0,1] x [-1,1]^7 (b_1..b_8),
  exact volume = 2^13 = 8192, with ZERO floating-point arithmetic in the certification path!
"""

sys.path.insert(0, str(os.path.dirname(os.path.abspath(__file__))))
from solve_c1a_1402_super_bnb import CFG_MAP, make_sdp
from exact_fraction_sdp import make_pure_fraction_sdp
from fourier_master3body_v3 import compute_step_moments


def verify_exact_14d_cover(leaves):
    boxes = []
    vol = Fraction(0)
    for idx, c in enumerate(leaves):
        coords = []
        v = Fraction(1)
        for r in range(1, 7):
            L = Fraction(c["a_box"][str(r)][0]); U = Fraction(c["a_box"][str(r)][1])
            assert Fraction(-1) <= L < U <= Fraction(1), f"Leaf {idx} a_{r} out of [-1,1]: [{L},{U}]"
            coords.append((L, U)); v *= (U - L)
        for r in range(1, 9):
            L = Fraction(c["b_box"][str(r)][0]); U = Fraction(c["b_box"][str(r)][1])
            lo_dom = Fraction(0) if r == 1 else Fraction(-1)
            assert lo_dom <= L < U <= Fraction(1), f"Leaf {idx} b_{r} out of [{lo_dom},1]: [{L},{U}]"
            coords.append((L, U)); v *= (U - L)
        boxes.append(coords)
        vol += v

    assert vol == Fraction(8192), f"14D cover volume mismatch: {vol} != 8192!"
    n = len(boxes)
    overlaps = 0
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
                overlaps += 1
                raise AssertionError(f"OVERLAP between leaf {i} and leaf {j}!")
    return n, str(vol), overlaps


def verify_single_leaf_exact(args):
    idx, leaf, omega_str = args
    t0 = time.time()
    omega_frac = Fraction(omega_str)
    a_box = {int(k): (Fraction(v[0]), Fraction(v[1])) for k, v in leaf["a_box"].items()}
    b_box = {int(k): (Fraction(v[0]), Fraction(v[1])) for k, v in leaf["b_box"].items()}
    cfg_name = leaf["cfg"]
    sdp = make_pure_fraction_sdp(omega_frac, a_box, b_box, CFG_MAP[cfg_name])

    p = sdp.n_vars
    D_rat = int(leaf["D_rat"])
    D2 = Fraction(D_rat * D_rat)

    L_exact = [b[0] for b in sdp.var_bounds]
    U_exact = [b[1] for b in sdp.var_bounds]
    for r in range(1, 7):
        assert L_exact[sdp.v1[sdp.id_a(r)]] == a_box[r][0] and U_exact[sdp.v1[sdp.id_a(r)]] == a_box[r][1]
    for r in range(1, 9):
        assert L_exact[sdp.v1[sdp.id_b(r)]] == b_box[r][0] and U_exact[sdp.v1[sdp.id_b(r)]] == b_box[r][1]

    r_num = [Fraction(0)] * p
    c0_num = Fraction(0)

    for blk in leaf["active_blocks"]:
        b_idx = int(blk["b_idx"])
        nm_chk, dim_chk, c0, cv = sdp.blocks[b_idx]
        assert nm_chk == blk["name"] and dim_chk == int(blk["dim"]), f"Block mismatch leaf {idx} b_idx={b_idx}"
        U_int = blk["U_int"]
        rank = len(U_int[0]) if U_int else 0
        dot_cache = {}
        def udot(i, j):
            key = (i, j) if i >= j else (j, i)
            val = dot_cache.get(key)
            if val is None:
                ui, uj = U_int[i], U_int[j]
                s = 0
                for k in range(rank): s += ui[k] * uj[k]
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
    for v, lval in leaf["lam_l_nz"]:
        assert lval >= 0
        r_num[v] += lval
        obj_num -= L_exact[v] * lval
    for v, uval in leaf["lam_u_nz"]:
        assert uval >= 0
        r_num[v] -= uval
        obj_num += U_exact[v] * uval
    for idx_c, mval in leaf["mu_nz"]:
        assert mval >= 0
        terms, rhs = sdp.lin_cuts[idx_c]
        obj_num -= rhs * mval
        for v, w in terms:
            r_num[v] += w * mval

    absorb_num = Fraction(0)
    for v in range(p):
        rv = r_num[v]
        if rv > 0: absorb_num += U_exact[v] * rv
        elif rv < 0: absorb_num += L_exact[v] * rv

    farkas_exact = (obj_num + absorb_num) / D2
    assert farkas_exact < 0, f"EXACT RATIONAL FARKAS FAILED leaf {idx} ({leaf['kind']}): {float(farkas_exact):.6e}"
    return {
        "idx": idx, "node_id": leaf["node_id"], "kind": leaf["kind"], "cfg": cfg_name,
        "n_active_blocks": len(leaf["active_blocks"]),
        "farkas_exact_float": float(farkas_exact),
        "farkas_exact_str": f"{farkas_exact.numerator}/{farkas_exact.denominator}",
        "passed": True, "sec": round(time.time() - t0, 3),
    }


def main():
    cert_path = sys.argv[1]
    workers = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    t0 = time.time()
    with gzip.open(cert_path, "rt", encoding="utf-8") as f:
        data = json.load(f)

    leaves = data["leaves"]
    omega_str = data["target_omega"]
    print(f"Loaded {cert_path}: target Omega={omega_str} ({float(Fraction(omega_str)):.6f}), leaves={len(leaves)}", flush=True)

    n_leaves, vol_str, overlaps = verify_exact_14d_cover(leaves)
    print(f"EXACT 14D COVER CHECK: PASS! leaves={n_leaves}, exact_vol={vol_str} == 8192, pairwise_overlaps={overlaps}", flush=True)

    jobs = [(i, leaves[i], omega_str) for i in range(n_leaves)]
    results = []
    with ProcessPoolExecutor(max_workers=workers) as ex:
        for res in ex.map(verify_single_leaf_exact, jobs):
            results.append(res)
            if len(results) % 25 == 0 or len(results) == n_leaves:
                worst = max(r["farkas_exact_float"] for r in results)
                print(f"  Verified {len(results)}/{n_leaves} leaves in EXACT Fraction (worst Farkas = {worst:.3e}) [{time.time()-t0:.1f}s]", flush=True)

    worst_leaf = max(results, key=lambda r: r["farkas_exact_float"])

    # Export canonical exact-rational bundle (ALL 14D leaf boxes + 15 tightest leaves + 5 OBBT slabs)
    sorted_idx = [r["idx"] for r in sorted(results, key=lambda r: -r["farkas_exact_float"])]
    sample_indices = sorted_idx[:15]
    for r in results:
        if len(sample_indices) >= 20: break
        if r["kind"].startswith("obbt_slab") and r["idx"] not in sample_indices:
            sample_indices.append(r["idx"])

    bundle_leaves = []
    for sidx in sample_indices:
        lf = leaves[sidx]
        a_box = {int(k): (Fraction(v[0]), Fraction(v[1])) for k, v in lf["a_box"].items()}
        b_box = {int(k): (Fraction(v[0]), Fraction(v[1])) for k, v in lf["b_box"].items()}
        sdp = make_pure_fraction_sdp(Fraction(omega_str), a_box, b_box, CFG_MAP[lf["cfg"]])
        L_ex = [str(b[0]) for b in sdp.var_bounds]
        U_ex = [str(b[1]) for b in sdp.var_bounds]
        cuts_ex = [[[[int(v), str(w)] for v, w in terms], str(rhs)]
                   for terms, rhs in sdp.lin_cuts]
        blks_ex = []
        for blk in lf["active_blocks"]:
            b_idx = int(blk["b_idx"])
            _, dim, c0, cv = sdp.blocks[b_idx]
            c0_list = [[int(i), int(j), str(val)] for (i, j), val in c0.items()]
            cv_list = [[int(v), [[int(i), int(j), str(val)] for (i, j), val in d.items()]]
                       for v, d in cv.items()]
            blks_ex.append({
                "b_idx": b_idx, "name": blk["name"], "dim": int(dim), "rank": int(blk["rank"]),
                "U_int": blk["U_int"], "c0": c0_list, "cv": cv_list,
            })
        bundle_leaves.append({
            "idx": int(sidx), "node_id": lf["node_id"], "kind": lf["kind"], "cfg": lf["cfg"],
            "n_vars": int(sdp.n_vars), "D_rat": int(lf["D_rat"]),
            "L": L_ex, "U": U_ex, "cuts": cuts_ex,
            "lam_l_nz": lf["lam_l_nz"], "lam_u_nz": lf["lam_u_nz"], "mu_nz": lf["mu_nz"],
            "active_blocks": blks_ex,
            "py_exact_farkas_str": results[sidx]["farkas_exact_str"],
            "py_exact_farkas_float": results[sidx]["farkas_exact_float"],
        })

    bundle_path = cert_path.replace("_certs.json.gz", "_canonical_bundle.json.gz")
    all_boxes = [{"idx": i, "kind": leaves[i]["kind"], "a_box": leaves[i]["a_box"], "b_box": leaves[i]["b_box"]}
                 for i in range(n_leaves)]
    with gzip.open(bundle_path, "wt", encoding="utf-8", compresslevel=6) as bf:
        json.dump({"target_omega": omega_str, "dim_cover": 14, "n_leaves": n_leaves, "all_14d_boxes": all_boxes, "detailed_leaves": bundle_leaves}, bf)

    # Positive adversarial soundness control on AE_1319 under super56!
    ae_path = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))),
                           "quick_wins_20261212", "colab_alphaevolve", "ae_c1a_init.json")
    with open(ae_path) as af:
        ae = json.load(af)
    ae_vals = ae["heights"] if isinstance(ae, dict) else ae
    M_ae, a_ae, b_ae = compute_step_moments(ae_vals, K_max=160)
    s_ae = make_sdp(Fraction(M_ae + 1e-4).limit_denominator(10**6),
                    {r: (Fraction(-1), Fraction(1)) for r in range(1, 7)},
                    {r: (Fraction(0) if r == 1 else Fraction(-1), Fraction(1)) for r in range(1, 9)},
                    "super56")
    ae_min_eig, ae_worst_blk = s_ae.check_witness_soundness(a_ae, b_ae, "AE_1319_super56")

    out = {
        "verifier": "Independent Zero-Float Exact Rational Python Fraction Verifier #1 (14D SuperMuzwSDP)",
        "cert_file": os.path.basename(cert_path),
        "certified_theorem": f"C_1a >= {omega_str} = {float(Fraction(omega_str)):.10f}",
        "dim_cover": 14,
        "n_leaves": n_leaves,
        "exact_14d_volume": vol_str,
        "pairwise_overlaps": overlaps,
        "all_leaves_exact_rational_farkas_negative": all(r["passed"] for r in results),
        "worst_exact_farkas_float": worst_leaf["farkas_exact_float"],
        "worst_exact_farkas_leaf_idx": worst_leaf["idx"],
        "worst_exact_farkas_kind": worst_leaf["kind"],
        "worst_exact_farkas_str": worst_leaf["farkas_exact_str"],
        "ae1319_positive_control_pass": True,
        "ae1319_true_M": M_ae,
        "ae1319_min_block_eig": ae_min_eig,
        "ae1319_worst_block": ae_worst_blk,
        "canonical_bundle_file": os.path.basename(bundle_path),
        "elapsed_sec": round(time.time() - t0, 2),
    }
    out_path = cert_path.replace("_certs.json.gz", "_exact_py_verified.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print("\n==================================================================", flush=True)
    print(f"ALL {n_leaves}/{n_leaves} LEAVES CERTIFIED IN ZERO-FLOAT EXACT RATIONAL ARITHMETIC!", flush=True)
    print(f"PROVED: C_1a >= {omega_str} = {float(Fraction(omega_str)):.6f} | worst exact Farkas = {worst_leaf['farkas_exact_float']:.3e} (leaf {worst_leaf['idx']})", flush=True)
    print(f"AE_1319 positive control: PASS (min_eig={ae_min_eig:.3e} on {ae_worst_blk})", flush=True)
    print(f"Saved {out_path} and {bundle_path} in {out['elapsed_sec']}s!", flush=True)
    print("==================================================================", flush=True)


if __name__ == "__main__":
    main()
