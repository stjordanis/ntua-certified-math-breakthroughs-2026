#!/usr/bin/env python3
"""
Wave-18 Hostile Soundness Referee #10A — Forged-Certificate Negative Controls
for `verify_ns169_referee10a.py`.

Zero `assert` statements. Tests clean acceptance under python3 and python3 -O,
plus 6 distinct mathematical/certificate forgeries under python3 -O.
"""
import argparse
import gzip
import json
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
VERIFIER = HERE / "referee10a_verify_ns169.py"


def run_verifier(python_flags: list[str], mps: Path, primal: Path, duals: Path, verifier: Path = VERIFIER) -> tuple[int, str, float]:
    cmd = [sys.executable] + python_flags + [
        str(verifier),
        "--mps", str(mps),
        "--primal", str(primal),
        "--duals", str(duals),
    ]
    t0 = time.perf_counter()
    p = subprocess.run(cmd, capture_output=True, text=True, check=False, timeout=120)
    dt = round(time.perf_counter() - t0, 3)
    msg = (p.stderr.strip() or p.stdout.strip())[:300]
    return p.returncode, msg, dt


def main() -> int:
    ap = argparse.ArgumentParser(description="Referee #10A Forged-Certificate Canary Suite for ns1690781")
    ap.add_argument("--mps", type=Path, default=Path("ns1690781.mps.gz"))
    ap.add_argument("--primal", type=Path, default=HERE / "ns1690781_exact_primal_sol6_repaired.json")
    ap.add_argument("--duals", type=Path, default=Path("ns169_1404_lp_duals.json.gz"))
    ap.add_argument("--verifier", type=Path, default=VERIFIER)
    ap.add_argument("--out", type=Path, default=None)
    args = ap.parse_args()
    orig_mps = args.mps
    orig_primal = args.primal
    orig_duals = args.duals

    base_primal = json.loads(orig_primal.read_text(encoding="utf-8"))
    results = []

    # Clean runs: standard python3 and python3 -O
    for label, flags in (("CLEAN_std", []), ("CLEAN_opt_O", ["-O"])):
        rc, msg, dt = run_verifier(flags, orig_mps, orig_primal, orig_duals, args.verifier)
        results.append({
            "case": label,
            "mode": " ".join(flags) or "std",
            "expected": "ACCEPT",
            "actual": "ACCEPT" if rc == 0 else "REJECT",
            "returncode": rc,
            "elapsed_s": dt,
            "passed": rc == 0,
            "detail": "SOUND_VERIFIED" if rc == 0 else msg,
        })

    # Load duals once to create fast targeted forged dual archives
    with gzip.open(orig_duals, "rt", encoding="utf-8") as f:
        base_duals = json.load(f)

    with tempfile.TemporaryDirectory(prefix="ref10a_ns169_canary_") as td:
        tdp = Path(td)
        forgeries = []

        # N01: Primal row violation (perturb XL1656S2T1 by +1/1000000000 -> breaks R2722/R5602!)
        p1 = json.loads(json.dumps(base_primal))
        p1["nonzero_vars_exact_rational"]["XL1656S2T1"] = "145700001/1000000000"
        f_p1 = tdp / "n01_primal.json"
        f_p1.write_text(json.dumps(p1), encoding="utf-8")
        forgeries.append(("N01_primal_1e9_row_violation", orig_mps, f_p1, orig_duals))

        # N02: Primal integrality violation (YL1392T3 = 1/2)
        p2 = json.loads(json.dumps(base_primal))
        p2["nonzero_vars_exact_rational"]["YL1392T3"] = "1/2"
        f_p2 = tdp / "n02_primal.json"
        f_p2.write_text(json.dumps(p2), encoding="utf-8")
        forgeries.append(("N02_primal_fractional_binary", orig_mps, f_p2, orig_duals))

        # N03: Primal wrong claimed objective (-930 instead of exact sol6)
        p3 = json.loads(json.dumps(base_primal))
        p3["exact_obj_num"] = "-930"
        p3["exact_obj_den"] = "1"
        f_p3 = tdp / "n03_primal.json"
        f_p3.write_text(json.dumps(p3), encoding="utf-8")
        forgeries.append(("N03_primal_fake_objective_neg930", orig_mps, f_p3, orig_duals))

        # N04: Missing 1 box from 1,404 partition
        f_d4 = tdp / "n04_duals.json.gz"
        with gzip.open(f_d4, "wt", encoding="utf-8", compresslevel=1) as gf:
            json.dump(base_duals[:-1], gf)
        forgeries.append(("N04_duals_missing_box_1403", orig_mps, orig_primal, f_d4))

        # N05: Fake Pigeonhole Infeasible claim on Box (17, 10, 3) (mutate in place, restore immediately)
        idx17 = next(i for i, item in enumerate(base_duals) if item["box"] == [17, 10, 3])
        orig_status = base_duals[idx17]["status"]
        base_duals[idx17]["status"] = "Infeasible"
        f_d5 = tdp / "n05_duals.json.gz"
        with gzip.open(f_d5, "wt", encoding="utf-8", compresslevel=1) as gf:
            json.dump(base_duals, gf)
        base_duals[idx17]["status"] = orig_status
        forgeries.append(("N05_fake_pigeonhole_infeasible_box17", orig_mps, orig_primal, f_d5))

        # N06: Zeroed/corrupted dual vector on tightest refuted Box (17, 10, 3) (mutate in place, restore immediately)
        orig_nz = base_duals[idx17]["row_dual_nz"]
        base_duals[idx17]["row_dual_nz"] = []
        f_d6 = tdp / "n06_duals.json.gz"
        with gzip.open(f_d6, "wt", encoding="utf-8", compresslevel=1) as gf:
            json.dump(base_duals, gf)
        base_duals[idx17]["row_dual_nz"] = orig_nz
        forgeries.append(("N06_zeroed_duals_tightest_box17", orig_mps, orig_primal, f_d6))

        # Free base_duals before spawning child python processes to stay well under 2 GB RAM
        del base_duals, orig_nz

        for name, mps_p, prim_p, dual_p in forgeries:
            rc, msg, dt = run_verifier(["-O"], mps_p, prim_p, dual_p, args.verifier)
            results.append({
                "case": name,
                "mode": "-O",
                "expected": "REJECT",
                "actual": "REJECT" if rc != 0 else "ACCEPT",
                "returncode": rc,
                "elapsed_s": dt,
                "passed": rc != 0,
                "detail": msg,
            })

    clean_ok = sum(1 for r in results if r["expected"] == "ACCEPT" and r["passed"])
    clean_tot = sum(1 for r in results if r["expected"] == "ACCEPT")
    forged_acc = sum(1 for r in results if r["expected"] == "REJECT" and r["actual"] == "ACCEPT")
    forged_tot = sum(1 for r in results if r["expected"] == "REJECT")
    summary = {
        "suite": "ns1690781_referee10a_canary",
        "clean_passed": clean_ok,
        "clean_total": clean_tot,
        "forged_accepted": forged_acc,
        "forged_total": forged_tot,
        "all_passed": (clean_ok == clean_tot and forged_acc == 0),
        "cases": results,
    }
    if args.out is not None:
        args.out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0 if summary["all_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
