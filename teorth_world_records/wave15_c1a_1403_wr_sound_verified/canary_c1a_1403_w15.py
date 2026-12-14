#!/usr/bin/env python3
"""Adversarial forgery canary suite for verify_c1a_w15_zero_float.py (7 mutations x {std, -O} = 14 forged runs).

MUST achieve 0 / 14 forged acceptances and 2 / 2 clean acceptances (`python` and `python -O`)!
"""
import copy
import gzip
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def run_verifier(verifier: Path, cert: Path, expected_omega: str, opt_flag: bool, workers: int = 4) -> bool:
    cmd = (
        [sys.executable]
        + (["-O"] if opt_flag else [])
        + [str(verifier), str(cert), "--expected-omega", expected_omega, "--workers", str(workers), "--skip-ae-control"]
    )
    p = subprocess.run(cmd, capture_output=True, text=True)
    return p.returncode == 0 and "VERIFIED_C1A_ZERO_FLOAT_EXACT" in p.stdout


def main():
    if len(sys.argv) != 3:
        print("Usage: canary_c1a_1403_w15.py <cert.json.gz> <expected_omega>")
        sys.exit(2)
    cert_path = Path(sys.argv[1]).resolve()
    expected_omega = sys.argv[2]
    verifier = Path(__file__).resolve().parent / "verify_c1a_w15_zero_float.py"

    with gzip.open(cert_path, "rt", encoding="utf-8") as f:
        base = json.load(f)

    # Clean check under BOTH normal python and python -O (full 113-leaf zero-float check!)
    clean_std = run_verifier(verifier, cert_path, expected_omega, False, workers=4)
    clean_opt = run_verifier(verifier, cert_path, expected_omega, True, workers=4)
    print(f"CLEAN CHECK (full 113 leaves): std={clean_std}, -O={clean_opt}", flush=True)
    if not (clean_std and clean_opt):
        raise RuntimeError("Clean C_1a certificate failed verification!")

    mutations = []

    # 1. Drop 1 leaf (incomplete 14D volume < 8192)
    m1 = copy.deepcopy(base)
    m1["leaves"] = m1["leaves"][:-1]
    mutations.append(("drop_one_leaf_incomplete_vol", m1))

    # 2. Overlapping boxes
    m2 = copy.deepcopy(base)
    m2["leaves"][-1]["a_box"] = copy.deepcopy(m2["leaves"][0]["a_box"])
    m2["leaves"][-1]["b_box"] = copy.deepcopy(m2["leaves"][0]["b_box"])
    mutations.append(("overlapping_leaf_boxes", m2))

    # 3. Negative Lagrange multiplier in lam_l_nz (on leaf 0)
    m3 = copy.deepcopy(base)
    m3["leaves"][0]["lam_l_nz"] = list(m3["leaves"][0]["lam_l_nz"]) + [[0, -1]]
    mutations.append(("negative_lam_l_multiplier", m3))

    # 4. Float injection in U_int Gram factor
    m4 = copy.deepcopy(base)
    m4["leaves"][0]["active_blocks"][0]["U_int"][0][0] = 1.5
    mutations.append(("float_gram_factor", m4))

    # 5. Claim inflated target_omega without valid duals
    m5 = copy.deepcopy(base)
    m5["target_omega"] = "3/2"
    mutations.append(("inflated_omega_3_over_2", m5))

    # 6. Zero out all active_blocks & multipliers on leaf 0 (destroys Farkas < 0)
    m6 = copy.deepcopy(base)
    m6["leaves"][0]["active_blocks"] = []
    m6["leaves"][0]["lam_l_nz"] = []
    m6["leaves"][0]["lam_u_nz"] = []
    m6["leaves"][0]["mu_nz"] = []
    mutations.append(("zeroed_leaf_duals", m6))

    # 7. Corrupt tightest upgraded super60_a6 leaf (put first so worker hits it immediately!)
    m7 = copy.deepcopy(base)
    s60_idx = next(i for i, lf in enumerate(m7["leaves"]) if lf.get("cfg") == "super60_a6")
    bad_lf = copy.deepcopy(m7["leaves"][s60_idx])
    bad_lf["active_blocks"] = bad_lf["active_blocks"][:1]
    m7["leaves"][s60_idx] = bad_lf
    m7["leaves"][0], m7["leaves"][s60_idx] = m7["leaves"][s60_idx], m7["leaves"][0]
    mutations.append(("truncated_super60_a6_blocks", m7))

    accepted = 0
    total = 0
    with tempfile.TemporaryDirectory() as td:
        for name, mobj in mutations:
            fp = Path(td) / f"{name}.json.gz"
            with gzip.open(fp, "wt", encoding="utf-8", compresslevel=1) as gz:
                json.dump(mobj, gz)
            for opt in (False, True):
                total += 1
                ok = run_verifier(verifier, fp, expected_omega, opt, workers=2)
                tag = "-O" if opt else "std"
                print(f"  CANARY [{name:28s} | {tag:3s}]: {'ACCEPTED (BUG!)' if ok else 'REJECTED (OK)'}", flush=True)
                if ok:
                    accepted += 1

    print(f"CANARY SUMMARY: {accepted} / {total} forged runs accepted (REQUIRED: 0 / {total})", flush=True)
    if accepted != 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
