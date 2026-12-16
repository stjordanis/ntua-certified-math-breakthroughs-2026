#!/usr/bin/env python3
"""Adversarial forgery canary suite for verify_ns169_reduction_and_duals.py.
Runs CLEAN + 6 adversarial mutations under BOTH `python3` and `python3 -O` (14 runs total).
Strictly lightweight (<= 1 GB RAM, 1 thread). Zero `assert` statements.
"""
import gzip
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent.parent
ROOT = OUT_DIR.parents[2]
NS_MPS = ROOT / "outputs" / "wave13_20261213" / "miplib_open_closer" / "instances" / "ns1690781.mps.gz"
VERIFIER = OUT_DIR / "scripts" / "verify_ns169_reduction_and_duals.py"
PRIMAL_JSON = OUT_DIR / "certificates" / "ns1690781_exact_primal_sol6_repaired.json"
DUALS_GZ = OUT_DIR / "certificates" / "ns169_1404_lp_duals.json.gz"


def run_ver(mps_p: Path, p_json: Path, d_gz: Path, opt_flag: bool):
    cmd = [sys.executable] + (["-O"] if opt_flag else []) + [str(VERIFIER), str(mps_p), str(p_json), str(d_gz)]
    cp = subprocess.run(cmd, capture_output=True, text=True, check=False)
    out = (cp.stdout + "\n" + cp.stderr).strip().splitlines()
    diag = out[-1] if out else "(no output)"
    return cp.returncode, diag


def main():
    if not DUALS_GZ.exists():
        raise RuntimeError(f"Missing dual archive: {DUALS_GZ}")
    p_base = json.loads(PRIMAL_JSON.read_text())
    d_base = json.loads(gzip.decompress(DUALS_GZ.read_bytes()).decode("utf-8"))

    results = []
    clean_ok = 0
    forged_acc = 0
    forged_tot = 0

    def record(name, opt_flag, rc, diag, expect_pass):
        nonlocal clean_ok, forged_acc, forged_tot
        mode = "python3 -O" if opt_flag else "python3   "
        print(f"[{name:26s} | {mode}] rc={rc} | {diag[:140]}", flush=True)
        results.append({"mutation": name, "mode": mode.strip(), "rc": rc, "diagnostic": diag})
        if expect_pass:
            if rc == 0:
                clean_ok += 1
        else:
            forged_tot += 1
            if rc == 0:
                forged_acc += 1

    # Clean runs
    for opt in (False, True):
        rc, diag = run_ver(NS_MPS, PRIMAL_JSON, DUALS_GZ, opt)
        record("CLEAN", opt, rc, diag, expect_pass=True)

    with tempfile.TemporaryDirectory(prefix="ns169_canary_") as td:
        tdir = Path(td)

        # M1: Wrong raw MPS SHA-256 in primal cert
        m1_p = tdir / "m1_primal.json"
        p1 = dict(p_base); p1["raw_mps_gz_sha256"] = "0" * 64
        m1_p.write_text(json.dumps(p1))
        for opt in (False, True):
            rc, diag = run_ver(NS_MPS, m1_p, DUALS_GZ, opt)
            record("M1_wrong_mps_sha", opt, rc, diag, expect_pass=False)

        # M2: Perturb primal continuous variable by +1/1000 (triggers exact Fraction row violation!)
        m2_p = tdir / "m2_primal.json"
        p2 = json.loads(json.dumps(p_base))
        k_xl = next(k for k in p2["nonzero_vars_exact_rational"] if k.startswith("XL"))
        p2["nonzero_vars_exact_rational"][k_xl] = "999/1000"
        m2_p.write_text(json.dumps(p2))
        for opt in (False, True):
            rc, diag = run_ver(NS_MPS, m2_p, DUALS_GZ, opt)
            record("M2_corrupt_primal_xl", opt, rc, diag, expect_pass=False)

        # M3: Fractional integer variable in primal witness
        m3_p = tdir / "m3_primal.json"
        p3 = json.loads(json.dumps(p_base))
        k_yl = next(k for k in p3["nonzero_vars_exact_rational"] if k.startswith("YL"))
        p3["nonzero_vars_exact_rational"][k_yl] = "1/2"
        m3_p.write_text(json.dumps(p3))
        for opt in (False, True):
            rc, diag = run_ver(NS_MPS, m3_p, DUALS_GZ, opt)
            record("M3_fractional_binary", opt, rc, diag, expect_pass=False)

        # M4: Forge claimed primal objective (-930 instead of exact -929.7106...)
        m4_p = tdir / "m4_primal.json"
        p4 = dict(p_base); p4["exact_obj_num"] = "-930"; p4["exact_obj_den"] = "1"
        m4_p.write_text(json.dumps(p4))
        for opt in (False, True):
            rc, diag = run_ver(NS_MPS, m4_p, DUALS_GZ, opt)
            record("M4_forged_primal_obj", opt, rc, diag, expect_pass=False)

        # M5: Drop 1 opening box from dual archive (1403 instead of 1404)
        m5_d = tdir / "m5_duals.json.gz"
        m5_d.write_bytes(gzip.compress(json.dumps(d_base[:-1]).encode("utf-8"), mtime=0))
        for opt in (False, True):
            rc, diag = run_ver(NS_MPS, PRIMAL_JSON, m5_d, opt)
            record("M5_missing_opening_box", opt, rc, diag, expect_pass=False)

        # M6: Corrupt dual multipliers of tightest refuted box (17,10,3) to all zeros (in-place to stay < 1.5 GB RAM!)
        m6_d = tdir / "m6_duals.json.gz"
        for e in d_base:
            if e["box"] == [17, 10, 3]:
                e["row_dual_nz"] = []
        m6_d.write_bytes(gzip.compress(json.dumps(d_base).encode("utf-8"), mtime=0))
        del d_base
        for opt in (False, True):
            rc, diag = run_ver(NS_MPS, PRIMAL_JSON, m6_d, opt)
            record("M6_corrupt_box_dual", opt, rc, diag, expect_pass=False)

    all_ok = (clean_ok == 2 and forged_acc == 0 and forged_tot == 12)
    print(f"\nCANARY SCORE: clean={clean_ok}/2, forged_accepted={forged_acc}/{forged_tot}, all_passed={all_ok}")
    receipt = {
        "clean_passed": clean_ok, "clean_total": 2,
        "forged_accepted": forged_acc, "forged_rejected": forged_tot - forged_acc, "forged_total": forged_tot,
        "all_passed": all_ok, "runs": results,
    }
    (OUT_DIR / "ns169_canary_receipt.json").write_text(json.dumps(receipt, indent=2))
    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
