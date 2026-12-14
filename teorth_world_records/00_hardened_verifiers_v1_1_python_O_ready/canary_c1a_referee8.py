"""Mission 2 Hostile Forged Negative Controls (10 attacks) + Positive Density Soundness Control
for C_{1a} >= 1403/1000 under python -O (ZERO asserts!)."""
import copy
from fractions import Fraction
import gzip
import json
import math
from pathlib import Path
import subprocess
import sys
import tempfile

SCRIPT_DIR = Path(__file__).resolve().parent
ROOT = SCRIPT_DIR.parents[3]
OUT_DIR = SCRIPT_DIR.parent
CERT_PATH = ROOT / "outputs/wave15_20261214/xmas10_and_c1a_closer/certificates/c1a_1403_super_certs.json.gz"
VERIFIER = SCRIPT_DIR / "verify_c1a_cleanroom_referee8.py"

sys.path.insert(0, str(SCRIPT_DIR))
import verify_c1a_cleanroom_referee8 as vc1a


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CANARY_RUNNER_FAILURE: {msg}")


def run_positive_density_soundness_controls() -> dict:
    """Independently verify that real nonnegative densities f >= 0 on [-1/4, 1/4] with int f = 1
    satisfy EVERY linear cut and EVERY PSD matrix block of CleanRoomC1aSDP!
    Tests:
      1. Uniform density f(x) = 2 on [-1/4, 1/4] -> g = f*f has ||g||_inf = 2.0 (at Omega = 2001/1000).
      2. Asymmetric 2-step density f(x) = 1 on [-1/4, 0), f(x) = 3 on [0, 1/4] (b_1 > 0!):
         g = f*f is piecewise linear with peak at t = 1/4? Let's compute exact peak:
           For t in [0, 1/2]:
             at t = 0: int_{-1/4}^{1/4} f(-x)f(x) dx = 2 * (1/4) * (1 * 3) = 3/2 = 1.5
             at t = 1/4: int_{0}^{1/4} f(1/4 - x)f(x) dx = (1/4) * 3 * 3 = 9/4 = 2.25!
             (and for t in (0, 1/4): overlap of [0,1/4] with [t-1/4, t] is [0,t] of len t (val 9) + [t,1/4] of len 1/4-t (val 3) + [t-1/4,0] of len 1/4-t (val 3) -> 9t + 6(1/4-t) = 1.5 + 3t, max at t=1/4 is 2.25!)
           Exact ||g||_inf = 9/4 = 2.25! Test at Omega = 2251/1000!
    """
    import numpy as np

    results = []
    # Case 1: Uniform f(x) = 2 on [-1/4, 1/4]
    # a_k = 2 * int_{-1/4}^{1/4} cos(2*pi*k*x) dx = 2 * sin(pi*k/2) / (pi*k)
    # b_k = 0
    def moments_uniform(K: int):
        a = {}
        b = {}
        for k in range(1, K + 1):
            a[k] = 2.0 * math.sin(math.pi * k / 2.0) / (math.pi * k)
            b[k] = 0.0
        return a, b

    # Case 2: Asymmetric 2-step f(x) = 1 on [-1/4, 0], 3 on [0, 1/4]
    # int_{-1/4}^{0} cos(2*pi*k*x) dx = sin(pi*k/2)/(2*pi*k)
    # int_{0}^{1/4} cos(2*pi*k*x) dx = sin(pi*k/2)/(2*pi*k)
    # => a_k = (1 + 3) * sin(pi*k/2)/(2*pi*k) = 2 * sin(pi*k/2)/(pi*k)
    # int_{0}^{1/4} sin(2*pi*k*x) dx = (1 - cos(pi*k/2))/(2*pi*k)
    # int_{-1/4}^{0} sin(2*pi*k*x) dx = -(1 - cos(pi*k/2))/(2*pi*k)
    # => b_k = (3 - 1) * (1 - cos(pi*k/2))/(2*pi*k) = (1 - cos(pi*k/2))/(pi*k)
    # Check b_1 = 1/pi = 0.318309886 > 0!
    def moments_asym2step(K: int):
        a = {}
        b = {}
        for k in range(1, K + 1):
            a[k] = 2.0 * math.sin(math.pi * k / 2.0) / (math.pi * k)
            b[k] = (1.0 - math.cos(math.pi * k / 2.0)) / (math.pi * k)
        return a, b

    cases = [
        ("uniform_f2", Fraction(2001, 1000), moments_uniform, "super60_a6"),
        ("asym_2step_b1pos", Fraction(2251, 1000), moments_asym2step, "super60_a6"),
        ("asym_2step_super56", Fraction(2251, 1000), moments_asym2step, "super56"),
        ("asym_2step_slab40", Fraction(2251, 1000), moments_asym2step, "slab40"),
    ]

    for cname, om, fn, cfg in cases:
        # Build tight rational box around true a_1..6, b_1..8
        a_true, b_true = fn(80)
        ab = {}
        bb = {}
        for k in range(1, 7):
            c = Fraction(round(a_true[k] * 1000), 1000)
            ab[k] = (max(Fraction(-1), c - Fraction(1, 50)), min(Fraction(1), c + Fraction(1, 50)))
        for k in range(1, 9):
            c = Fraction(round(b_true[k] * 1000), 1000)
            lo_m = Fraction(0) if k == 1 else Fraction(-1)
            bb[k] = (max(lo_m, c - Fraction(1, 50)), min(Fraction(1), c + Fraction(1, 50)))

        sdp = vc1a.CleanRoomC1aSDP(om, ab, bb, cfg)
        K = sdp.K
        # Populate exact true primal vector x in R^{n_vars}
        x = np.zeros(sdp.n_vars, dtype=np.float64)
        def mval(mid: int) -> float:
            if mid == 0: return 1.0
            return a_true[mid] if mid <= K else b_true[mid - K]

        for vid, nm in enumerate(sdp.names):
            if nm.startswith("a_"):
                x[vid] = a_true[int(nm[2:])]
            elif nm.startswith("b_"):
                x[vid] = b_true[int(nm[2:])]
            elif nm.startswith("m2_"):
                _, s1, s2 = nm.split("_")
                x[vid] = mval(int(s1)) * mval(int(s2))
            elif nm.startswith("m3_"):
                _, s1, s2, s3 = nm.split("_")
                x[vid] = mval(int(s1)) * mval(int(s2)) * mval(int(s3))
            elif nm.startswith("Wzw_"):
                M = sdp.p["M_uzw"]
                _, si, sj = nm.split("_")
                i, j = int(si), int(sj)
                def zw_v(idx):
                    if idx < M:
                        k = idx + 1
                        return a_true[k]**2 - b_true[k]**2
                    k = idx - M + 1
                    return 2.0 * a_true[k] * b_true[k]
                x[vid] = zw_v(i) * zw_v(j)
            elif nm.startswith("qtail_"):
                k = int(nm.split("_")[1])
                x[vid] = (a_true[k]**2 + b_true[k]**2)**2
            elif nm.startswith("c3_") or nm.startswith("c4_"):
                parts = nm.split("_")
                tag, k = parts[1], int(parts[2])
                ak, bk = a_true[k], b_true[k]
                zk = ak*ak - bk*bk
                wk = 2.0 * ak * bk
                rk = ak*ak + bk*bk
                mp = {"az": ak*zk, "aw": ak*wk, "bz": bk*zk, "bw": bk*wk, "uz": rk*zk, "uw": rk*wk}
                x[vid] = mp[tag]
            else:
                raise RuntimeError(f"Unhandled var {nm}")

        # Check all variable bounds
        min_bnd_slack = 1e9
        for v, (lo, hi) in enumerate(sdp.bounds):
            s = min(x[v] - float(lo), float(hi) - x[v])
            if s < min_bnd_slack:
                min_bnd_slack = s
        # Check all linear cuts
        min_cut_slack = 1e9
        for terms, rhs in sdp.cuts:
            lhs = sum(float(w) * x[v] for v, w in terms)
            s = lhs - float(rhs)
            if s < min_cut_slack:
                min_cut_slack = s
        # Check ALL PSD blocks!
        min_eig_all = 1e9
        worst_blk = None
        for bname, bdim, c0, cv in sdp.blocks:
            Mmat = np.zeros((bdim, bdim), dtype=np.float64)
            for (i, j), w in c0.items():
                fw = float(w)
                Mmat[i, j] += fw
                if i != j:
                    Mmat[j, i] += fw
            for v, ents in cv.items():
                xv = x[v]
                for (i, j), w in ents.items():
                    fw = float(w) * xv
                    Mmat[i, j] += fw
                    if i != j:
                        Mmat[j, i] += fw
            ev = float(np.linalg.eigvalsh(Mmat)[0])
            if ev < min_eig_all:
                min_eig_all = ev
                worst_blk = bname

        must(min_bnd_slack >= -1e-12, f"{cname}: bound violation {min_bnd_slack}")
        must(min_cut_slack >= -1e-12, f"{cname}: cut violation {min_cut_slack}")
        must(min_eig_all >= -1e-10, f"{cname}: PSD violation {min_eig_all} on {worst_blk}")
        results.append({
            "case": cname,
            "cfg": cfg,
            "omega": str(om),
            "n_vars": sdp.n_vars,
            "n_cuts": len(sdp.cuts),
            "n_blocks": len(sdp.blocks),
            "min_bnd_slack": min_bnd_slack,
            "min_cut_slack": min_cut_slack,
            "min_eig": min_eig_all,
            "worst_blk": worst_blk,
            "feasible_verified": True,
        })
        print(f"  [POSITIVE SOUNDNESS PASS] {cname} ({cfg}): min_bnd={min_bnd_slack:.2e} "
              f"min_cut={min_cut_slack:.2e} min_eig={min_eig_all:.2e} ({worst_blk})")
    return {"all_passed": True, "cases": results}


def run_negative_controls() -> dict:
    raw = json.loads(gzip.decompress(CERT_PATH.read_bytes()).decode("utf-8"))
    attacks = []

    def run_forged_cli(name: str, mutated: dict, leaves_arg: str = "") -> dict:
        with tempfile.NamedTemporaryFile(suffix=".json.gz", delete=False) as tf:
            tmp_path = Path(tf.name)
        try:
            tmp_path.write_bytes(gzip.compress(json.dumps(mutated).encode("utf-8"), compresslevel=1))
            cmd = [sys.executable, "-O", str(VERIFIER), "--cert", str(tmp_path), "--workers", "1"]
            if leaves_arg:
                cmd += ["--leaves", leaves_arg]
            proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
            rejected = (proc.returncode != 0)
            err = (proc.stderr or proc.stdout).strip().splitlines()[-1] if (proc.stderr or proc.stdout).strip() else ""
            must(rejected, f"ATTACK {name} WAS WRONGLY ACCEPTED under python -O!!")
            print(f"  [NC REJECTED -O] {name}: rc={proc.returncode} | {err[:140]}")
            return {"attack": name, "python_mode": "-O", "rejected": rejected, "rc": proc.returncode, "reason": err[:220]}
        finally:
            if tmp_path.exists():
                tmp_path.unlink()

    # NC1: Drop 1 leaf (112 leaves -> volume < 8192)
    m1 = copy.deepcopy(raw)
    m1["leaves"].pop()
    m1["n_leaves"] = len(m1["leaves"])
    attacks.append(run_forged_cli("NC1_drop_one_leaf", m1, "0"))

    # NC2: Shrink 1 box by 1/10000 (keeps 113 leaves, breaks volume == 8192)
    m2 = copy.deepcopy(raw)
    hi_old = Fraction(m2["leaves"][0]["a_box"]["1"][1])
    hi_new = hi_old - Fraction(1, 10000)
    m2["leaves"][0]["a_box"]["1"][1] = f"{hi_new.numerator}/{hi_new.denominator}"
    attacks.append(run_forged_cli("NC2_shrink_box_1e4", m2, "0"))

    # NC3: Duplicate a leaf to fake total volume == 8192 while leaving a gap (overlap attack!)
    # Replace leaf 112 with a copy of leaf 111 AND expand leaf 0 so total vol equals 8192?
    # Even cleaner: split leaf 0 in half? No, duplicate leaf 0 over leaf 1 (overlap) + adjust another leaf?
    # Simplest: duplicate leaf 0 (two identical copies, drop nothing? No, replace leaf 1 with leaf 0 -> 113 leaves, overlap!)
    m3 = copy.deepcopy(raw)
    # Find two leaves with identical volume! Let's check leaf 111 and 112:
    # Actually replace leaf 112 with leaf 111 -> guaranteed overlap! Even if volume differs, overlap check fires first!
    # Better yet: take TWO leaves of the EXACT SAME volume (e.g. sibling B&B leaves!) and duplicate one over the other so sum(vol) == 8192 EXACTLY!
    def leaf_vol(lf):
        v = Fraction(1)
        for k in range(1, 7): v *= Fraction(lf["a_box"][str(k)][1]) - Fraction(lf["a_box"][str(k)][0])
        for k in range(1, 9): v *= Fraction(lf["b_box"][str(k)][1]) - Fraction(lf["b_box"][str(k)][0])
        return v
    vols = [leaf_vol(lf) for lf in m3["leaves"]]
    pair = None
    for i in range(len(vols)):
        for j in range(i + 1, len(vols)):
            if vols[i] == vols[j]:
                pair = (i, j)
                break
        if pair:
            break
    must(pair is not None, "Could not find equal-volume sibling leaves for fake-volume overlap test")
    m3["leaves"][pair[1]] = copy.deepcopy(m3["leaves"][pair[0]])
    attacks.append(run_forged_cli(f"NC3_duplicate_equal_vol_leaf_{pair[0]}_over_{pair[1]}", m3, "0"))

    # NC4: Raise target from 1403/1000 to 1404/1000 (on tightest leaf 82)
    # Note: verifier checks target == 1403/1000 first; ALSO test directly calling verify_leaf_exact with omega=1404/1000!
    m4 = copy.deepcopy(raw)
    m4["target_omega"] = "1404/1000"
    attacks.append(run_forged_cli("NC4a_raise_target_1404_cli", m4, "82"))

    # NC4b: Direct verify_leaf_exact at omega=1404/1000 on leaf 82 (bypassing header check, testing pure Farkas math!)
    cmd_4b = [
        sys.executable, "-O", "-c",
        (
            "import gzip, json, sys; from fractions import Fraction; "
            f"sys.path.insert(0, {str(SCRIPT_DIR)!r}); "
            "import verify_c1a_cleanroom_referee8 as v; "
            f"d = json.loads(gzip.decompress(open({str(CERT_PATH)!r}, 'rb').read())); "
            "v.verify_leaf_exact(Fraction(1404, 1000), d['leaves'][82], 82)"
        )
    ]
    p4b = subprocess.run(cmd_4b, capture_output=True, text=True, check=False)
    must(p4b.returncode != 0, "NC4b_raise_target_1404_math WRONGLY ACCEPTED!")
    err4b = p4b.stderr.strip().splitlines()[-1]
    print(f"  [NC REJECTED -O] NC4b_raise_target_1404_math: rc={p4b.returncode} | {err4b[:140]}")
    attacks.append({"attack": "NC4b_raise_target_1404_math", "python_mode": "-O", "rejected": True, "rc": p4b.returncode, "reason": err4b[:220]})

    # NC5: Violate Farkas non-negativity on lam_l_nz
    m5 = copy.deepcopy(raw)
    m5["leaves"][0]["lam_l_nz"][0][1] = -abs(m5["leaves"][0]["lam_l_nz"][0][1]) - 1
    attacks.append(run_forged_cli("NC5_negative_lam_l", m5, "0"))

    # NC6: Violate Farkas non-negativity on lam_u_nz
    m6 = copy.deepcopy(raw)
    m6["leaves"][0]["lam_u_nz"][0][1] = -abs(m6["leaves"][0]["lam_u_nz"][0][1]) - 1
    attacks.append(run_forged_cli("NC6_negative_lam_u", m6, "0"))

    # NC7: Violate Farkas non-negativity on mu_nz
    m7 = copy.deepcopy(raw)
    m7["leaves"][0]["mu_nz"][0][1] = -abs(m7["leaves"][0]["mu_nz"][0][1]) - 1
    attacks.append(run_forged_cli("NC7_negative_mu", m7, "0"))

    # NC8: Perturb 1 matrix entry in exact_rational_ldlt_psd to break PSD (must reject under -O!)
    cmd_8 = [
        sys.executable, "-O", "-c",
        (
            "import sys; "
            f"sys.path.insert(0, {str(SCRIPT_DIR)!r}); "
            "import verify_c1a_cleanroom_referee8 as v; "
            "ok, _, _ = v.exact_rational_ldlt_psd([[4, 2, 0], [2, 1, 1], [0, 1, 5]]); "
            "v.must(ok, 'Non-PSD matrix rejected by exact rational LDLT')"
        )
    ]
    p8 = subprocess.run(cmd_8, capture_output=True, text=True, check=False)
    must(p8.returncode != 0, "NC8_break_psd_ldlt WRONGLY ACCEPTED!")
    err8 = p8.stderr.strip().splitlines()[-1]
    print(f"  [NC REJECTED -O] NC8_break_psd_ldlt: rc={p8.returncode} | {err8[:140]}")
    attacks.append({"attack": "NC8_break_psd_ldlt", "python_mode": "-O", "rejected": True, "rc": p8.returncode, "reason": err8[:220]})

    # NC9: Perturb 1 integer entry in U_int of tightest leaf 82 (D_rat=10^9 -> +10^7 shifts S/D^2 by ~1e-4 >> 8.7e-7, breaking Farkas < 0!)
    m9 = copy.deepcopy(raw)
    m9["leaves"][82]["active_blocks"][0]["U_int"][0][0] += 10_000_000
    attacks.append(run_forged_cli("NC9_perturb_U_int_leaf82", m9, "82"))

    # NC10: Domain escape (b_box['1'][0] < 0 violating b_1 >= 0 symmetry domain!)
    m10 = copy.deepcopy(raw)
    # Find a leaf with b_1 lo == 0
    li = next(i for i, lf in enumerate(m10["leaves"]) if Fraction(lf["b_box"]["1"][0]) == 0)
    m10["leaves"][li]["b_box"]["1"][0] = "-1/100"
    attacks.append(run_forged_cli("NC10_b1_negative_domain_escape", m10, str(li)))

    return {
        "total_attacks": len(attacks),
        "rejected_count": sum(1 for a in attacks if a["rejected"]),
        "accepted_count": sum(1 for a in attacks if not a["rejected"]),
        "attacks": attacks,
    }


def main() -> None:
    print("=== Mission 2 Positive Soundness Controls (Real Feasible Densities) ===", flush=True)
    pos = run_positive_density_soundness_controls()
    print("\n=== Mission 2 Hostile Forged Negative Controls (python -O) ===", flush=True)
    ncs = run_negative_controls()
    out = {"positive_soundness_controls": pos, "negative_controls": ncs, "status": "ALL_PASSED"}
    out_file = OUT_DIR / "logs" / "c1a_1403_referee8_canaries.json"
    out_file.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nC1A_CANARIES_DONE: positive={len(pos['cases'])}/{len(pos['cases'])} PASS | "
          f"forged_rejected={ncs['rejected_count']}/{ncs['total_attacks']} (0 accepted under -O)")


if __name__ == "__main__":
    main()
