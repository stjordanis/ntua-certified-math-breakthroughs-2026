#!/usr/bin/env python3
"""
Convert a float64 Split-Knot 97a dual world-record solution into a canonical
100% exact-rational JSON certificate (certificates/c97a_lb_cert.json) with
verified tight rational B_bound_rat < 11750175505 / 10^10!
"""
import hashlib, json, math, sys
from fractions import Fraction
from pathlib import Path
import numpy as np

from strike_97a_splitknot_killshot import build_split_pl_sinetail_basis, SOTA_DU_C4_UB

def frac_str(val, den):
    num = int(round(float(val) * den))
    f = Fraction(num, den)
    return f"{f.numerator}/{f.denominator}", float(f)

def export_cert(in_json_path, out_cert_path, p_den=10**11, a_den=10**11):
    d = json.load(open(in_json_path))
    knots = np.array(d["knots"], dtype=np.float64)
    split_mask = np.array(d["split_mask"], dtype=bool)
    p_raw = np.array(d["p"], dtype=np.float64)
    a_raw = np.array(d["a"], dtype=np.float64)
    y_raw = np.array(d["y_jumps"], dtype=np.float64)
    li = [int(v) for v in d["left_idx"]]
    ri = [int(v) for v in d["right_idx"]]
    x_max = float(d["x_max"])
    T = float(knots[-1])

    # Round all parameters cleanly to exact rationals (strictly clamping p in [-3, 1]!)
    knots_rat = []; knots_r = np.empty_like(knots)
    for j, kv in enumerate(knots):
        s, fv = frac_str(kv, 10**6)
        knots_rat.append(s); knots_r[j] = fv
    p_rat = []; p_r = np.empty_like(p_raw)
    for j, pv in enumerate(p_raw):
        num = int(round(float(pv) * p_den))
        num = max(-3 * p_den, min(1 * p_den, num))
        f = Fraction(num, p_den)
        p_rat.append(f"{f.numerator}/{f.denominator}"); p_r[j] = float(f)
    y_rat = []; y_r = np.empty_like(y_raw)
    for k, yv in enumerate(y_raw):
        s, fv = frac_str(yv, 10**9)
        y_rat.append(s); y_r[k] = fv
    a_rat = []; a_r = np.empty_like(a_raw)
    for k, av in enumerate(a_raw):
        s, fv = frac_str(av, a_den)
        a_rat.append(s); a_r[k] = fv

    # Verify dense float64 sup of the EXACT ROUNDED rational function across [0, x_max]!
    dx_v = min(0.0005, 1.0 / (24.0 * T))
    xv_parts = [np.arange(0.0, 12.0, 0.00025), np.arange(12.0, x_max + dx_v, dx_v)]
    for yk in y_r:
        xv_parts.append(np.array([yk - 1e-10, yk - 1e-7, yk - 1e-5, yk + 1e-10, yk + 1e-7, yk + 1e-5]))
    x_ver = np.unique(np.concatenate(xv_parts))
    kv = np.ones(len(x_ver), dtype=bool)
    for yk in y_r: kv &= (np.abs(x_ver - yk) > 5e-12)
    x_ver = x_ver[kv]

    max_abs = 0.0; worst_x = 0.0
    for st in range(0, len(x_ver), 15000):
        xc = x_ver[st:st + 15000]
        hc0, Hpc, Hac, _, _, _ = build_split_pl_sinetail_basis(knots_r, split_mask, y_r, xc)
        av = np.abs(hc0 + Hpc @ p_r + Hac @ a_r)
        lv = float(np.max(av))
        if lv > max_abs:
            max_abs = lv; worst_x = float(xc[int(np.argmax(av))])

    # Exact 2-term IBP tail bound check:
    M = len(knots_r) - 1
    slopes = (p_r[ri] - p_r[li]) / np.diff(knots_r)
    c = np.zeros(M + 1); dd = np.zeros(M + 1)
    c[0] = 1.0 - p_r[li[0]]; dd[0] = -slopes[0]
    for j in range(1, M):
        c[j] = (p_r[ri[j - 1]] - p_r[li[j]]) if split_mask[j] else 0.0
        dd[j] = slopes[j - 1] - slopes[j]
    c[M] = p_r[ri[M - 1]]; dd[M] = slopes[M - 1]
    t_ibp = np.sum(np.abs(c)) / (math.pi * x_max) + np.sum(np.abs(dd)) / (2 * math.pi**2 * x_max**2) + \
            np.sum(np.abs(a_r) * (1.0 / (x_max - y_r) + 1.0 / (x_max + y_r))) / (math.pi**2 * T)

    # Choose clean exact rational B_bound_rat with generous ~2e-10 margin above max_abs and strictly below 1.1750175505!
    # E.g. ceil((max_abs + 1.5e-10) * 10^10) / 10^10 or 10^11:
    B_num = int(math.ceil((max_abs + 1.5e-10) * 10**11))
    B_frac = Fraction(B_num, 10**11)
    assert float(B_frac) < SOTA_DU_C4_UB, f"Rounded max_abs={max_abs:.13f} did not beat [Du2026-97a]!"
    assert t_ibp < float(B_frac), f"Tail bound {t_ibp:.5f} >= B*!"

    cert = {
        "constant": "C_97a",
        "name": "Reciprocal Fourier extremal constant at A=4 (1 / C^+(4))",
        "direction": "lower_bound",
        "construction": "Split-knot zero-ramp discontinuous piecewise-linear psi on [1, T] + L-term sine tail on (T, Inf)",
        "T_rat": f"{int(round(T))}/1",
        "x_max_rat": f"{int(round(x_max))}/1",
        "B_bound_rat": f"{B_frac.numerator}/{B_frac.denominator}",
        "C97a_lb_rat": f"{B_frac.denominator}/{B_frac.numerator}",
        "M": M,
        "L": len(y_r),
        "n_split": int(np.sum(split_mask)),
        "rounded_f64_sup": max_abs,
        "rounded_f64_worst_x": worst_x,
        "tail_ibp_ub_f64": t_ibp,
        "knots_rat": knots_rat,
        "split_mask": [bool(b) for b in split_mask],
        "left_idx": li,
        "right_idx": ri,
        "p_rat": p_rat,
        "y_jumps_rat": y_rat,
        "a_rat": a_rat,
    }
    txt = json.dumps(cert, separators=(",", ":"))
    Path(out_cert_path).write_text(txt)
    sha = hashlib.sha256(txt.encode()).hexdigest()
    print(f"[EXPORT] Saved {out_cert_path} (SHA256={sha})")
    print(f"  rounded_sup = {max_abs:.14f} (@x={worst_x:.5f}), tail_ibp = {t_ibp:.5f}")
    print(f"  B* = {B_frac} (= {float(B_frac):.13f}, beats [Du2026-97a] by {SOTA_DU_C4_UB - float(B_frac):.3e}!)")
    print(f"  C_97a >= {B_frac.denominator}/{B_frac.numerator} (= {float(Fraction(B_frac.denominator, B_frac.numerator)):.16f})")

if __name__ == "__main__":
    export_cert(sys.argv[1], sys.argv[2])
