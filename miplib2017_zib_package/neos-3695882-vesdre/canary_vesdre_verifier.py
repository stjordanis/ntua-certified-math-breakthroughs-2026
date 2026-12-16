#!/usr/bin/env python3
"""Adversarial Forgery Canary Suite for verify_vesdre_bcp_certificate.py!
Runs 7 distinct surgical forgery mutations x {python3, python3 -O} = 14 forged runs (+ 2 clean runs).
ZERO `assert` statements; requires 0 / 14 forged runs accepted and 2 / 2 clean runs accepted!"""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def run_verifier(py_flags, verifier, mps, cert, replay_bin):
    cmd = ["python3"] + py_flags + [str(verifier), str(mps), str(cert), str(replay_bin), "4"]
    p = subprocess.run(cmd, capture_output=True, text=True, check=False)
    return p.returncode, p.stdout, p.stderr


def main():
    mps = Path(sys.argv[1])
    cert_orig = Path(sys.argv[2])
    verifier = Path(sys.argv[3])
    replay_bin = sys.argv[4]

    base = json.load(open(cert_orig, "r", encoding="utf-8"))
    mutations = []

    # M1: Inflate leaf 0 claimed exact_lb_scaled by +100000
    m1 = copy.deepcopy(base)
    m1["leaves"][0]["cert"]["exact_lb_scaled"] += 100000
    mutations.append(("M1_inflate_leaf_claimed_lb", m1))

    # M2: Illegal positive v_row_int (+1) on <= 5 vehicle constraint
    m2 = copy.deepcopy(base)
    m2["leaves"][0]["cert"]["v_row_int"] = 1
    mutations.append(("M2_positive_v_dual", m2))

    # M3: Illegal positive SR dual (+1) on <= 1 SR cut (or inject fake positive SR cut)
    m3 = copy.deepcopy(base)
    m3["leaves"][0]["cert"]["sr_cuts"].append([1, 2, 3, 1])
    mutations.append(("M3_positive_sr_dual", m3))

    # M4: Drop last leaf from tree (incomplete branch coverage!)
    m4 = copy.deepcopy(base)
    dropped_id = str(m4["leaves"][-1]["node_id"])
    m4["leaves"] = m4["leaves"][:-1]
    mutations.append((f"M4_drop_leaf_{dropped_id}", m4))

    # M5: Mutate a leaf branch path (break complementary arc partition)
    m5 = copy.deepcopy(base)
    if m5["leaves"][0]["branches"]:
        m5["leaves"][0]["branches"][0][2] ^= 1
    else:
        m5["leaves"][0]["branches"] = [[1, 2, 0]]
    mutations.append(("M5_corrupt_branch_path", m5))

    # M6: Inflate customer dual pi_int[0] by +500000 (triggers live negative-RC route rejection in independent DP!)
    m6 = copy.deepcopy(base)
    m6["leaves"][0]["cert"]["pi_int"][0] += 500000
    m6["leaves"][0]["cert"]["exact_lb_scaled"] += 500000
    mutations.append(("M6_corrupt_pi_dual_live_dp", m6))

    # M7: Corrupt primal incumbent (claim dur10 = incumbent_dur10 - 1)
    m7 = copy.deepcopy(base)
    m7["incumbent_dur10"] -= 1
    mutations.append(("M7_forged_incumbent_obj", m7))

    # M8: Duplicate branch direction on both children at root (missing x_{u,v}=1 half!)
    m8 = copy.deepcopy(base)
    c1 = str(m8["tree_nodes"]["0"]["child1"])
    m8["tree_nodes"]["0"]["child1"] = m8["tree_nodes"]["0"]["child0"]
    mutations.append(("M8_duplicate_root_child", m8))

    # M9: Swap two customers in primal incumbent to violate capacity/TW/objective!
    m9 = copy.deepcopy(base)
    m9["incumbent_routes"][0].append(m9["incumbent_routes"][1].pop())
    mutations.append(("M9_corrupt_primal_route", m9))

    forged_accepted = 0
    total_forged = 0
    clean_passed = 0
    details = []

    with tempfile.TemporaryDirectory() as td:
        for mode_name, py_flags in [("std", []), ("-O", ["-O"])]:
            rc, out, err = run_verifier(py_flags, verifier, mps, cert_orig, replay_bin)
            ok = (rc == 0)
            if ok:
                clean_passed += 1
            details.append({"case": f"CLEAN_{mode_name}", "expected": "PASS", "got_rc": rc, "ok": ok})
            print(f"[CLEAN {mode_name:3s}] rc={rc} ({'PASS' if ok else 'FAIL'})", flush=True)

        for name, mdata in mutations:
            mp = Path(td) / f"{name}.json"
            with open(mp, "w", encoding="utf-8") as f:
                json.dump(mdata, f)
            for mode_name, py_flags in [("std", []), ("-O", ["-O"])]:
                total_forged += 1
                rc, out, err = run_verifier(py_flags, verifier, mps, mp, replay_bin)
                rejected = (rc != 0)
                if not rejected:
                    forged_accepted += 1
                msg = (err.strip().splitlines()[-1] if err.strip() else out.strip()[:80])
                details.append({"case": f"{name}_{mode_name}", "expected": "REJECT", "got_rc": rc, "rejected": rejected, "msg": msg[:160]})
                print(f"[FORGE {name:28s} {mode_name:3s}] rc={rc} ({'REJECTED_OK' if rejected else 'ACCEPTED_BUG!!'}) {msg[:90]}", flush=True)

    summary = {
        "clean_passed": clean_passed,
        "clean_total": 2,
        "forged_accepted": forged_accepted,
        "forged_total": total_forged,
        "all_passed": (clean_passed == 2 and forged_accepted == 0),
        "details": details,
    }
    print("\nCANARY_SUMMARY:", json.dumps(summary, indent=2))
    if not summary["all_passed"]:
        raise RuntimeError(f"CANARY SUITE FAILED: clean={clean_passed}/2 forged_accepted={forged_accepted}/{total_forged}")


if __name__ == "__main__":
    main()
