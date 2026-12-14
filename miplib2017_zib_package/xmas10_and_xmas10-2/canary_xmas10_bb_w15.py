#!/usr/bin/env python3
"""Adversarial forgery canary suite for verify_xmas10_bb_w15.py (10 mutations x {std, -O} = 20 forged runs).

MUST achieve 0 / 20 forged acceptances!
"""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def run_verifier(verifier: Path, mps: Path, cert: Path, replay: Path, opt_flag: bool, workers: int = 2) -> bool:
    cmd = (
        [sys.executable]
        + (["-O"] if opt_flag else [])
        + [str(verifier), str(mps), str(cert), str(replay), str(workers)]
    )
    p = subprocess.run(cmd, capture_output=True, text=True)
    return p.returncode == 0 and "VERIFIED_ZERO_TRUST_BB_CLOSED_497" in p.stdout


def first_leaf(nd: dict) -> dict:
    t = nd["type"]
    if t == "pruned_leaf":
        return nd
    if t == "r3742_split":
        return first_leaf(nd["children"][0])
    if t == "binary_cell_split":
        return first_leaf(nd["child_0"])
    raise RuntimeError(f"Unexpected node type {t}")


def main():
    if len(sys.argv) != 4:
        print("Usage: canary_xmas10_bb_w15.py <mps.gz> <bb_cert.json> <replay_bin>")
        sys.exit(2)
    mps = Path(sys.argv[1]).resolve()
    cert_path = Path(sys.argv[2]).resolve()
    replay = Path(sys.argv[3]).resolve()
    verifier = Path(__file__).resolve().parent / "verify_xmas10_bb_w15.py"

    base = json.loads(cert_path.read_text(encoding="utf-8"))
    mutations = []

    # 1. Forged equality split (replace R3742 with fake non-MPS equality)
    m1 = copy.deepcopy(base)
    m1["tree"]["equality_cells"] = [[0, 1], [0, 2], [0, 3]]
    mutations.append(("forged_non_mps_equality_split", m1))

    # 2. Missing branch in R3742 split (drop 3rd child)
    m2 = copy.deepcopy(base)
    m2["tree"]["children"] = m2["tree"]["children"][:2]
    mutations.append(("missing_r3742_branch", m2))

    # 3. Forged extra branch_fix injected into a leaf (not justified by tree path!)
    m3 = copy.deepcopy(base)
    first_leaf(m3["tree"])["branch_fixes"].append([15, 0, 0])
    mutations.append(("forged_extra_leaf_branch_fix", m3))

    # 4. Open leaf disguised inside tree
    m4 = copy.deepcopy(base)
    first_leaf(m4["tree"])["type"] = "open_leaf"
    mutations.append(("open_leaf_in_tree", m4))

    # 5. Negative inequality multiplier in a leaf
    m5 = copy.deepcopy(base)
    first_leaf(m5["tree"])["multipliers_int"]["al"][0][5] = -1000000
    mutations.append(("negative_al_multiplier", m5))

    # 6. Float multiplier injection
    m6 = copy.deepcopy(base)
    first_leaf(m6["tree"])["multipliers_int"]["mu"][0][0] = 123.45
    mutations.append(("float_multiplier", m6))

    # 7. Incomplete strip partition
    m7 = copy.deepcopy(base)
    m7["strips"][-1][1] = 28
    mutations.append(("incomplete_strip_partition", m7))

    # 8. Forged cross_eq not in raw MPS
    m8 = copy.deepcopy(base)
    m8["cross_eqs"] = list(m8.get("cross_eqs", [])) + [{"name": "FAKE", "terms": [[0, 0, 0, 1], [1, 0, 0, 1]], "rhs": 0}]
    mutations.append(("forged_cross_eq", m8))

    # 9. Forged worst_leaf_scaled metadata tampering
    m9 = copy.deepcopy(base)
    m9["worst_leaf_scaled"] -= 1
    mutations.append(("forged_worst_leaf_scaled", m9))

    # 10. Tampered leaf strip_vals_scaled (triggers exact DP replay mismatch!)
    m10 = copy.deepcopy(base)
    lf10 = first_leaf(m10["tree"])
    lf10["strip_vals_scaled"][0] -= 1
    lf10["total_scaled"] -= 1
    mutations.append(("forged_leaf_strip_val_replay", m10))

    accepted = 0
    total = 0
    with tempfile.TemporaryDirectory() as td:
        for name, mobj in mutations:
            fp = Path(td) / f"{name}.json"
            fp.write_text(json.dumps(mobj), encoding="utf-8")
            for opt in (False, True):
                total += 1
                ok = run_verifier(verifier, mps, fp, replay, opt, workers=1)
                tag = "-O" if opt else "std"
                print(f"  CANARY [{name:30s} | {tag:3s}]: {'ACCEPTED (BUG!)' if ok else 'REJECTED (OK)'}", flush=True)
                if ok:
                    accepted += 1

    print(f"CANARY SUMMARY: {accepted} / {total} forged runs accepted (REQUIRED: 0 / {total})", flush=True)
    if accepted != 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
