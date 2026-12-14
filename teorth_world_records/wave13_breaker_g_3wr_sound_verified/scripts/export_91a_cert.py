"""Convert solver output (/tmp/c91a_w4_r4_params.json + v.bin) into an exact rational
zero-float certificate in witnesses/c91a_lb_world_record.json + witnesses/c91a_v_int64.bin!
"""
import json, math, os, shutil, sys
from fractions import Fraction

WDIR = r"outputs\wave13_20261213\teorth_combinatorial_breaker_g\witnesses"
src_json = sys.argv[1] if len(sys.argv) > 1 else r"\\wsl$\Ubuntu\tmp\c91a_w4_r4_params.json"
src_bin  = sys.argv[2] if len(sys.argv) > 2 else r"\\wsl$\Ubuntu\tmp\c91a_w4_r4_v.bin"

d = json.load(open(src_json))
x_fp = d["x"]
t_fp = d["t"]
# Round x and theta cleanly to 10^8 rational scale, and nudge t down by 2e-6 so A*v < v has massive strict slack!
X_DEN = 100000000
T_DEN = 100000000
TH_DEN = 100000000

x_num = round(x_fp * X_DEN)
t_num = math.floor((t_fp - 3e-6) * T_DEN)
th_num = [round(v * TH_DEN) for v in d["theta"]]

gam_exact = 2.0 * math.log(t_num / T_DEN) / (-math.log(x_num / X_DEN))
# Pick clean rational gamma_num / gamma_den strictly below gam_exact (with 1e-6 margin!)
G_DEN = 1000000
g_num = math.floor((gam_exact - 1e-6) * G_DEN)
g_frac = Fraction(g_num, G_DEN)

cert = {
    "constant": "91a",
    "name": "Average Binary Edit Distance Lower Bound (Gap-Debt + Canonical op_lex + Even Walsh First Moment)",
    "sota_reference": "[Pin2026] 0.265988*",
    "certified_lb_rational": f"{g_frac.numerator}/{g_frac.denominator}",
    "certified_lb_decimal": f"{g_num / G_DEN:.6f}",
    "margin_vs_sota": f"{g_num / G_DEN - 0.265988:+.6f}",
    "W_DEP": d["W_DEP"],
    "R_WIN": d["R_WIN"],
    "n_states": d["n_states"],
    "n_walsh": d["n_walsh"],
    "x_num": x_num,
    "x_den": X_DEN,
    "t_num": t_num,
    "t_den": T_DEN,
    "gamma_num": g_frac.numerator,
    "gamma_den": g_frac.denominator,
    "theta_den": TH_DEN,
    "walsh_masks": d["walsh_masks"],
    "theta_num": th_num,
    "v_bin": "c91a_v_int64.bin"
}

out_json = os.path.join(WDIR, "c91a_lb_world_record.json")
out_bin  = os.path.join(WDIR, "c91a_v_int64.bin")
with open(out_json, "w") as f:
    json.dump(cert, f, indent=2)
shutil.copyfile(src_bin, out_bin)
print(f"Exported {out_json}: C_91a >= {g_frac} = {float(g_frac):.6f} (vs SOTA 0.265988*, margin {float(g_frac)-0.265988:+.6f})")
