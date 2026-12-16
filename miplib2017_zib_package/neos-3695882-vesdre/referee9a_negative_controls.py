#!/usr/bin/env python3
"""
Wave-17 Hostile Zero-Shared-Code Soundness Referee #9A
Hostile Forged Negative-Control Attack Suite (14 distinct attacks x {python3, python3 -O})
Plus zero-bwd brute-force DP cross-check on tightest leaves (30006 & 30008).

Governance:
  - ZERO assert statements (safe under python3 -O).
  - ZERO eval/exec/compile/pickle/shell=True.
  - Cross-platform pathlib paths (AUD-INV-03).
"""

import copy
import gzip
import json
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Any, Callable, Dict, List, Tuple


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"NEGATIVE_CONTROL_FAIL: {msg}")


def run_nobwd_spot_check(dp_bin: Path, dp_input_path: Path, target_ids: List[int]) -> List[Dict[str, Any]]:
    """Run --ng-prev --no-bwd (ZERO backward pruning, ZERO cutoff) single-threaded on selected tightest leaves."""
    lines = dp_input_path.read_text(encoding="utf-8").splitlines()
    # Parse header + instance (1 + 34 + 36 = 71 lines)
    header_lines = lines[:71]
    require(header_lines[0].startswith("INSTANCE "), "Malformed dp_input header")
    require(lines[71].startswith("LEAVES "), "Malformed LEAVES header")
    n_leaves = int(lines[71].split()[1])
    pos = 72
    selected_blocks: List[List[str]] = []
    for _ in range(n_leaves):
        start = pos
        leaf_hdr = lines[pos].split()
        nid = int(leaf_hdr[1])
        pos += 3  # LEAF, pi, ng_nbr
        nb = int(lines[pos])
        pos += 1 + nb
        nsr = int(lines[pos])
        pos += 1 + nsr
        if nid in target_ids:
            selected_blocks.append(lines[start:pos])

    require(len(selected_blocks) == len(target_ids), f"Expected {len(target_ids)} leaves, got {len(selected_blocks)}")
    out_results = []
    for blk in selected_blocks:
        payload = "\n".join(header_lines + ["LEAVES 1"] + blk) + "\n"
        t0 = time.perf_counter()
        proc = subprocess.run(
            [str(dp_bin), "--ng-prev", "--no-bwd", "--threads", "1"],
            input=payload,
            text=True,
            capture_output=True,
            check=False,
        )
        sec = time.perf_counter() - t0
        require(proc.returncode == 0, f"no-bwd DP failed: {proc.stderr}")
        parts = proc.stdout.strip().split()
        require(len(parts) == 8 and parts[0] == "RESULT", f"Bad no-bwd output: {proc.stdout}")
        out_results.append({
            "node_id": int(parts[1]),
            "cert_min_rc": int(parts[3]),
            "rhs_dual": int(parts[4]),
            "true_lag_lb": int(parts[5]),
            "labels_generated": int(parts[6]),
            "labels_kept": int(parts[7]),
            "seconds": round(sec, 3),
        })
    return out_results


def build_attacks() -> List[Tuple[str, str, str, Callable[[Dict[str, Any], str, str], Tuple[Dict[str, Any], str, str]]]]:
    """Return 14 surgical hostile attacks: (id, description, expected_error_substr, mutator_fn)."""

    def a01_drop_leaf(cert, sol, mps):
        c = copy.deepcopy(cert)
        c["leaves"] = [lf for lf in c["leaves"] if lf["node_id"] != 30008]
        c["pruned_leaves_count"] = len(c["leaves"])
        return c, sol, mps

    def a02_flip_branch_polarity(cert, sol, mps):
        c = copy.deepcopy(cert)
        for lf in c["leaves"]:
            if lf["node_id"] == 6:
                lf["branches"][1][2] = 0
        return c, sol, mps

    def a03_positive_sr_dual(cert, sol, mps):
        c = copy.deepcopy(cert)
        for lf in c["leaves"]:
            if lf["node_id"] == 6:
                lf["cert"]["sr_cuts"][0][3] = 1
        return c, sol, mps

    def a04_non_distinct_sr_cut(cert, sol, mps):
        c = copy.deepcopy(cert)
        for lf in c["leaves"]:
            if lf["node_id"] == 6:
                lf["cert"]["sr_cuts"][0][1] = lf["cert"]["sr_cuts"][0][0]
        return c, sol, mps

    def a05_inject_4cust_sr_cut(cert, sol, mps):
        c = copy.deepcopy(cert)
        for lf in c["leaves"]:
            if lf["node_id"] == 6:
                lf["cert"]["sr_cuts"].append([1, 2, 3, 4, -1000000])
        return c, sol, mps

    def a06_shift_pi_live_dp(cert, sol, mps):
        c = copy.deepcopy(cert)
        for lf in c["leaves"]:
            if lf["node_id"] == 6:
                lf["cert"]["pi_int"][0] += 500000
                lf["cert"]["exact_lb_scaled"] += 500000
        return c, sol, mps

    def a07_lower_leaf_lb_below_518_4(cert, sol, mps):
        c = copy.deepcopy(cert)
        for lf in c["leaves"]:
            if lf["node_id"] == 30006:
                # Decrease pi[0] by 500,000 so dual is still DP-valid (higher rc) but LB drops to 518.3504245 <= 518.4!
                lf["cert"]["pi_int"][0] -= 500000
                lf["cert"]["exact_lb_scaled"] -= 500000
        c["worst_leaf_lb_scaled"] -= 500000
        c["global_dual_lb_scaled"] -= 500000
        return c, sol, mps

    def a08_inflate_claimed_lb_by_1(cert, sol, mps):
        c = copy.deepcopy(cert)
        for lf in c["leaves"]:
            if lf["node_id"] == 30006:
                lf["cert"]["exact_lb_scaled"] += 1
        return c, sol, mps

    def a09_positive_v_row_dual(cert, sol, mps):
        c = copy.deepcopy(cert)
        for lf in c["leaves"]:
            if lf["node_id"] == 6:
                lf["cert"]["v_row_int"] = 1
        return c, sol, mps

    def a10_mutate_primal_binary_fractional(cert, sol, mps):
        new_sol = sol.replace("C0192 1\n", "C0192 0.5\n", 1)
        require(new_sol != sol, "Failed to mutate C0192 in sol")
        return cert, new_sol, mps

    def a11_break_primal_tw_constraint(cert, sol, mps):
        # C0119 is T_{3,10} with lower time window 150.0; shift to 149.9 to break raw MPS TW row!
        new_sol = sol.replace("C0119 150.0\n", "C0119 149.9\n", 1)
        require(new_sol != sol, "Failed to mutate C0119 in sol")
        return cert, new_sol, mps

    def a12_tamper_mps_01_lattice(cert, sol, mps):
        # Change RHS of R185345 from -29996.7 to -29996.75 (breaks 0.1-lattice!)
        target = "R185345   -29996.7"
        idx = mps.find(target)
        require(idx != -1, "Could not locate R185345 RHS in raw MPS")
        new_mps = mps[:idx] + "R185345   -29996.75" + mps[idx + len(target):]
        return cert, sol, new_mps

    def a13_corrupt_mps_var_bound(cert, sol, mps):
        # Corrupt UP BOUND C0181 1 -> UP BOUND C0181 2 (non-binary integer var!)
        target = " UP BOUND     C0181     1"
        idx = mps.find(target)
        require(idx != -1, "Could not locate C0181 UP bound in raw MPS")
        new_mps = mps[:idx] + " UP BOUND     C0181     2" + mps[idx + len(target):]
        return cert, sol, new_mps

    def a14_tamper_mps_non_tu_cont(cert, sol, mps):
        # Corrupt continuous coefficient C0001 R185345 -1 -> -2 (breaks TU difference matrix!)
        target = "    C0001     R185345   -1\n"
        idx = mps.find(target)
        require(idx != -1, "Could not locate C0001 R185345 in raw MPS")
        new_mps = mps[:idx] + "    C0001     R185345   -2\n" + mps[idx + len(target):]
        return cert, sol, new_mps

    return [
        ("A01_drop_one_leaf", "Delete leaf 30008 from leaves array (adjusting count to 15)", "Missing leaves", a01_drop_leaf),
        ("A02_flip_branch_polarity", "Flip branch polarity [2,8,1]->[2,8,0] in leaf 6", "branches mismatch", a02_flip_branch_polarity),
        ("A03_positive_sr_dual", "Set illegal positive SR cut dual +1 on <=1 cut in leaf 6", "illegal positive dual", a03_positive_sr_dual),
        ("A04_non_distinct_sr_cut", "Corrupt SR cut triple in leaf 6 to [10,10,25]", "non-distinct customers", a04_non_distinct_sr_cut),
        ("A05_inject_4cust_sr_cut", "Inject invalid 4-customer SR cut [1,2,3,4,-1000000] with RHS 1", "malformed", a05_inject_4cust_sr_cut),
        ("A06_shift_pi_live_dp", "Shift pi[0] and claimed LB by +500,000 in leaf 6 (caught LIVE by C++20 DP!)", "FORGED/INFLATED bound", a06_shift_pi_live_dp),
        ("A07_lower_leaf_lb_below_518_4", "Lower leaf 30006 pi[0] & LB by -500,000 below 518.4 cutoff", "FAILS optimality cutoff", a07_lower_leaf_lb_below_518_4),
        ("A08_inflate_claimed_lb_by_1", "Inflate leaf 30006 claimed exact_lb_scaled by +1 unit (5184004246)", "FORGED/INFLATED bound", a08_inflate_claimed_lb_by_1),
        ("A09_positive_v_row_dual", "Set illegal positive v_row_int=+1 on <=5 vehicle row in leaf 6", "illegal v_row_int", a09_positive_v_row_dual),
        ("A10_mutate_primal_binary", "Mutate primal binary C0192 from 1 to fractional 0.5", "integrality violations", a10_mutate_primal_binary_fractional),
        ("A11_break_primal_tw", "Break primal time-window C0119 (T_{3,10}: 150.0 -> 149.9)", "row violations", a11_break_primal_tw_constraint),
        ("A12_tamper_mps_01_lattice", "Tamper raw MPS R185345 RHS -29996.7 -> -29996.75 (breaks 0.1-lattice)", "Non-0.1-lattice", a12_tamper_mps_01_lattice),
        ("A13_corrupt_mps_var_bound", "Corrupt raw MPS bound UP C0181 1 -> 2 (breaks binary domain)", "not binary", a13_corrupt_mps_var_bound),
        ("A14_tamper_mps_non_tu_cont", "Tamper raw MPS cont coeff C0001 R185345 -1 -> -2 (breaks TU)", "Non-TU", a14_tamper_mps_non_tu_cont),
    ]


def execute_single_run(
    verifier_py: Path,
    dp_bin: Path,
    mps_path: Path,
    sol_path: Path,
    cert_path: Path,
    py_opt: bool,
    threads: int,
) -> Tuple[int, str, str, float]:
    cmd = [sys.executable]
    if py_opt:
        cmd.append("-O")
    cmd.extend([
        str(verifier_py),
        "--mps", str(mps_path),
        "--sol", str(sol_path),
        "--cert", str(cert_path),
        "--dp-bin", str(dp_bin),
        "--mode", "ng-prev",
        "--threads", str(threads),
    ])
    t0 = time.perf_counter()
    proc = subprocess.run(cmd, text=True, capture_output=True, check=False)
    return proc.returncode, proc.stdout.strip(), proc.stderr.strip(), time.perf_counter() - t0


def main() -> None:
    this_dir = Path(__file__).resolve().parent
    repo_root = this_dir.parents[2]
    verifier_py = this_dir / "referee9a_full_verifier.py"
    dp_bin = Path("/tmp/referee9a_exact_dp")
    dp_input = Path("/tmp/referee9a_dp_input.txt")

    orig_mps = repo_root / "outputs" / "wave13_20261213" / "miplib_open_closer" / "instances" / "neos-3695882-vesdre.mps.gz"
    orig_cert = repo_root / "outputs" / "wave17_20261214" / "miplib_closer_b" / "certificates" / "neos-3695882-vesdre_opt518_5_bcp_cert.json.gz"
    orig_sol = repo_root / "outputs" / "wave17_20261214" / "miplib_closer_b" / "certificates" / "neos-3695882-vesdre_exact_518_5.sol.gz"

    print("=== [1/2] ZERO-BWD BRUTE-FORCE SPOT CHECK ON TIGHTEST LEAVES (30006, 30008) ===")
    nobwd_res = run_nobwd_spot_check(dp_bin, dp_input, [30006, 30008])
    for r in nobwd_res:
        print(f"  no-bwd leaf={r['node_id']}: cert_min_rc={r['cert_min_rc']} lb={r['true_lag_lb']} gen={r['labels_generated']} kept={r['labels_kept']} sec={r['seconds']}s")
    expected_nobwd = {30006: 5184004245, 30008: 5184007194}
    for r in nobwd_res:
        require(r["true_lag_lb"] == expected_nobwd[r["node_id"]], f"no-bwd mismatch on leaf {r['node_id']}")
    print("  ZERO-BWD SPOT CHECK PASSED (2/2 EXACT MATCH ON TIGHTEST LEAVES!)\n")

    print("=== [2/2] HOSTILE NEGATIVE-CONTROL ATTACK SUITE (14 ATTACKS x {python3, python3 -O}) ===")
    base_cert = json.loads(gzip.decompress(orig_cert.read_bytes()).decode("utf-8"))
    base_sol = gzip.decompress(orig_sol.read_bytes()).decode("utf-8")
    base_mps = gzip.decompress(orig_mps.read_bytes()).decode("utf-8")

    attacks = build_attacks()
    tmp_root = Path(tempfile.mkdtemp(prefix="referee9a_attacks_"))
    try:
        jobs = []
        for aid, desc, exp_sub, mutator in attacks:
            adir = tmp_root / aid
            adir.mkdir(parents=True, exist_ok=True)
            m_cert, m_sol, m_mps = mutator(base_cert, base_sol, base_mps)
            cert_p = adir / "cert.json.gz"
            cert_p.write_bytes(gzip.compress(json.dumps(m_cert).encode("utf-8")))
            if m_sol != base_sol:
                sol_p = adir / "sol.sol.gz"
                sol_p.write_bytes(gzip.compress(m_sol.encode("utf-8")))
            else:
                sol_p = orig_sol
            if m_mps != base_mps:
                mps_p = adir / "model.mps.gz"
                mps_p.write_bytes(gzip.compress(m_mps.encode("utf-8")))
            else:
                mps_p = orig_mps
            for py_opt in (False, True):
                jobs.append((aid, desc, exp_sub, py_opt, mps_p, sol_p, cert_p))

        results_map: Dict[Tuple[str, bool], Dict[str, Any]] = {}
        with ThreadPoolExecutor(max_workers=4) as pool:
            fut_map = {
                pool.submit(execute_single_run, verifier_py, dp_bin, mps_p, sol_p, cert_p, py_opt, 2): (aid, desc, exp_sub, py_opt)
                for (aid, desc, exp_sub, py_opt, mps_p, sol_p, cert_p) in jobs
            }
            for fut in as_completed(fut_map):
                aid, desc, exp_sub, py_opt = fut_map[fut]
                rc, out, err, sec = fut.result()
                rejected = (rc != 0)
                diag = err if err else out
                sem_ok = (exp_sub in diag)
                results_map[(aid, py_opt)] = {
                    "attack_id": aid,
                    "description": desc,
                    "python_O": py_opt,
                    "returncode": rc,
                    "rejected": rejected,
                    "expected_diagnostic_substr": exp_sub,
                    "semantic_match": sem_ok,
                    "diagnostic": diag,
                    "seconds": round(sec, 2),
                }
                tag = "REJECT_OK" if (rejected and sem_ok) else "FAIL_UNEXPECTED"
                py_lbl = "py3-O" if py_opt else "py3  "
                print(f"  [{tag}] {aid:30s} ({py_lbl}) rc={rc} ({sec:5.1f}s) | {diag[:120]}")
    finally:
        shutil.rmtree(tmp_root, ignore_errors=True)

    ordered = []
    for aid, _, _, _ in attacks:
        for py_opt in (False, True):
            ordered.append(results_map[(aid, py_opt)])

    total_forged = len(ordered)
    forged_rejected = sum(1 for r in ordered if r["rejected"])
    forged_accepted = total_forged - forged_rejected
    semantic_matched = sum(1 for r in ordered if r["rejected"] and r["semantic_match"])

    summary = {
        "zero_bwd_spot_checks": nobwd_res,
        "total_forged_runs": total_forged,
        "distinct_attacks": len(attacks),
        "forged_rejected": forged_rejected,
        "forged_accepted": forged_accepted,
        "semantic_diagnostic_matches": semantic_matched,
        "all_forgeries_rejected": (forged_accepted == 0 and semantic_matched == total_forged),
        "runs": ordered,
    }
    out_path = this_dir / "negative_controls_results.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"\nNEGATIVE_CONTROLS_SUMMARY: rejected={forged_rejected}/{total_forged}, accepted={forged_accepted}, semantic_match={semantic_matched}/{total_forged}")
    require(summary["all_forgeries_rejected"], "At least one forged attack was not cleanly rejected with expected diagnostic!")
    print("ALL_HOSTILE_NEGATIVE_CONTROLS_PASSED")


if __name__ == "__main__":
    main()
