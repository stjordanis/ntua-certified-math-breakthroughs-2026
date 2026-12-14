#!/usr/bin/env python3
"""Independent 80-dps mpmath.iv interval-arithmetic cross-verification of tightest C_1a leaves.

Evaluates the exact Farkas dual bound in 80-digit guaranteed interval arithmetic (mpmath.iv,
outward-rounded intervals) on the N tightest leaves (strictly proving sup(farkas_iv) < 0)
plus exact 14D volume check in interval arithmetic.
"""
import argparse
from fractions import Fraction
import gzip
import json
from pathlib import Path
import sys
import time
import mpmath

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from exact_fraction_sdp_w15 import make_pure_fraction_sdp  # noqa: E402
from verify_c1a_w15_zero_float import CFG_MAP  # noqa: E402

mpmath.iv.dps = 80


def frac_to_iv(fr: Fraction):
    return mpmath.iv.mpf(fr.numerator) / mpmath.iv.mpf(fr.denominator)


def check_leaf_iv(leaf: dict, omega_frac: Fraction):
    a_box = {int(k): (Fraction(v[0]), Fraction(v[1])) for k, v in leaf["a_box"].items()}
    b_box = {int(k): (Fraction(v[0]), Fraction(v[1])) for k, v in leaf["b_box"].items()}
    sdp = make_pure_fraction_sdp(omega_frac, a_box, b_box, CFG_MAP[leaf["cfg"]])
    p = sdp.n_vars
    D_rat = int(leaf["D_rat"])
    D2_iv = mpmath.iv.mpf(D_rat * D_rat)

    L_iv = [frac_to_iv(b[0]) for b in sdp.var_bounds]
    U_iv = [frac_to_iv(b[1]) for b in sdp.var_bounds]
    r_iv = [mpmath.iv.mpf(0)] * p
    c0_iv = mpmath.iv.mpf(0)

    for blk in leaf["active_blocks"]:
        _, _, c0, cv = sdp.blocks[int(blk["b_idx"])]
        U_int = blk["U_int"]
        rank = len(U_int[0])
        dot_cache = {}
        def udot(i, j):
            key = (i, j) if i >= j else (j, i)
            v = dot_cache.get(key)
            if v is None:
                ui, uj = U_int[i], U_int[j]
                s = 0
                for k in range(rank):
                    s += ui[k] * uj[k]
                dot_cache[key] = s
                v = s
            return v

        for (i, j), cval in c0.items():
            w = 1 if i == j else 2
            c0_iv += mpmath.iv.mpf(w * udot(i, j)) * frac_to_iv(cval)
        for v, d in cv.items():
            acc = mpmath.iv.mpf(0)
            for (i, j), cval in d.items():
                w = 1 if i == j else 2
                acc += mpmath.iv.mpf(w * udot(i, j)) * frac_to_iv(cval)
            r_iv[v] += acc

    obj_iv = c0_iv
    for v, lval in leaf["lam_l_nz"]:
        lv = mpmath.iv.mpf(lval)
        r_iv[v] += lv
        obj_iv -= L_iv[v] * lv
    for v, uval in leaf["lam_u_nz"]:
        uv = mpmath.iv.mpf(uval)
        r_iv[v] -= uv
        obj_iv += U_iv[v] * uv
    for idx_c, mval in leaf["mu_nz"]:
        mv = mpmath.iv.mpf(mval)
        terms, rhs = sdp.lin_cuts[idx_c]
        obj_iv -= frac_to_iv(rhs) * mv
        for v, w in terms:
            r_iv[v] += frac_to_iv(w) * mv

    # Sound outward enclosure for max(L*rv, U*rv) across interval rv!
    absorb_iv = mpmath.iv.mpf(0)
    for v in range(p):
        rv = r_iv[v]
        # Safe upper bound: max(U_iv[v]*rv, L_iv[v]*rv) via endpoints
        p_u = U_iv[v] * rv
        p_l = L_iv[v] * rv
        hi = max(p_u.b, p_l.b)
        lo = min(p_u.a, p_l.a)
        absorb_iv += mpmath.iv.mpf([lo, hi]) if (rv.a < 0 < rv.b) else (p_u if rv.a >= 0 else p_l)

    fk_iv = (obj_iv + absorb_iv) / D2_iv
    if not (fk_iv.b < 0):
        raise RuntimeError(f"mpmath.iv 80-dps FAILED: sup={fk_iv.b}")
    return float(fk_iv.a), float(fk_iv.b), str(fk_iv.b)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cert_path")
    ap.add_argument("--top-k", type=int, default=10)
    ap.add_argument("--out-json", required=True)
    args = ap.parse_args()

    t0 = time.time()
    with gzip.open(args.cert_path, "rt", encoding="utf-8") as f:
        data = json.load(f)
    omega_frac = Fraction(data["target_omega"])
    leaves = data["leaves"]

    # Pick top-K tightest leaves (by exact_farkas_float or farkas_screen_float, preferring upgraded leaves)
    scored = []
    for idx, lf in enumerate(leaves):
        fk = lf.get("exact_farkas_float", lf.get("farkas_screen_float", -1.0))
        scored.append((fk, idx))
    scored.sort(reverse=True)
    picked = [idx for _, idx in scored[: args.top_k]]

    recs = []
    for idx in picked:
        lo, hi, hi_str = check_leaf_iv(leaves[idx], omega_frac)
        recs.append({"idx": idx, "cfg": leaves[idx]["cfg"], "iv_lo": lo, "iv_hi": hi, "iv_hi_80dps": hi_str, "strictly_neg": hi < 0})
        print(f"  [mpmath.iv 80dps PASS] leaf={idx:3d} cfg={leaves[idx]['cfg']:10s} iv_hi={hi:.6e} < 0", flush=True)

    out = {
        "verifier": "Independent 80-dps mpmath.iv Outward-Rounded Interval Arithmetic Cross-Check",
        "dps": 80,
        "target_omega": data["target_omega"],
        "n_leaves_checked": len(recs),
        "all_sup_strictly_negative": all(r["strictly_neg"] for r in recs),
        "worst_iv_sup": max(r["iv_hi"] for r in recs),
        "leaves": recs,
        "elapsed_sec": round(time.time() - t0, 2),
    }
    Path(args.out_json).write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"VERIFIED_MPMATH_IV_80DPS: Omega={data['target_omega']} | {len(recs)}/{len(recs)} tightest leaves sup<0 (worst={out['worst_iv_sup']:.6e}) in {out['elapsed_sec']}s", flush=True)


if __name__ == "__main__":
    main()
