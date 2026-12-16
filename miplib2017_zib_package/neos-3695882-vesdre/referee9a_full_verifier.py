#!/usr/bin/env python3
"""
Wave-17 Hostile Zero-Shared-Code Soundness Referee #9A
Complete End-to-End Clean-Room Verifier for neos-3695882-vesdre (OPT_EXACT = 518.5 = 1037/2)

Checks performed from scratch on immutable raw inputs:
  1. SHA-256 of raw .mps.gz (compressed & decompressed), .sol.gz, and .cert.json.gz.
  2. Full exact fractions.Fraction parse of ALL 191,504 rows, 6,135 cols, 5,955 binaries.
  3. Exact 0.1-Lattice & Total Unimodularity (TU) Theorem proof directly from raw MPS.
  4. Exact zero-violation primal check of .sol.gz against ALL 191,504 rows & bounds.
  5. Exact route-duration (E, D, U) recurrence cross-check against explicit Bellman-Ford LP formula
     on all 5 incumbent routes + 2,000 deterministic random routes.
  6. Exact B&B binary partition tree completeness (measure = 1/1, 0 gaps, 0 illegal fixings)
     and ALL rank-1 3-customer SR cuts soundness (|S|=3 distinct in 1..34, mu <= 0, v_row <= 0).
  7. Independent clean-room C++20 exact pricing DP replay across ALL 16 leaves using ONLY
     raw-MPS-extracted routing data (ZERO heuristics, ZERO U==1500 shortcut, __int128 arithmetic).

Governance:
  - ZERO shared code with miplib_closer_b.
  - ZERO assert statements (strictly identical behavior under python3 and python3 -O).
  - ZERO eval/exec/compile/pickle/shell=True.
  - Cross-platform pathlib paths (AUD-INV-03).
"""

import argparse
import gzip
import hashlib
import json
import random
import subprocess
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple

from referee9a_audit_core import (
    is_strict_int,
    parse_raw_mps_exact,
    require,
    sha256_bytes,
    verify_01_lattice_and_extract_vrptw,
    verify_primal_sol_exact,
    verify_tree_and_sr_cuts,
)


def exact_duration_bellman_ford(route: List[int], vrptw: Dict[str, Any]) -> Optional[int]:
    """
    Independent exact shortest/longest-path evaluation of minimum duration
    min (T_{m+1} - T_0) subject to raw-MPS difference inequalities:
      T_r - T_{r-1} >= t_{v_{r-1}, v_r}
      e_{v_r} <= T_r <= l_{v_r}  (r = 1..m)
      T_0 >= 0, T_{m+1} >= 0
    Returns exact duration in tenths, or None if infeasible.
    """
    nodes = [0] + route + [35]
    m = len(route)
    t10 = vrptw["travel10"]
    e10 = vrptw["e10"]
    l10 = vrptw["l10"]

    # Prefix sums S[k] = sum_{j=0}^{k-1} t_{nodes[j], nodes[j+1]}
    S = [0] * (m + 2)
    for j in range(m + 1):
        S[j + 1] = S[j] + t10[(nodes[j], nodes[j + 1])]

    # Exact feasibility check: for all 0 <= a <= b <= m, e_a + (S[b] - S[a]) <= l_b
    for b in range(1, m + 1):
        if S[b] > l10[nodes[b]]:
            return None
        for a in range(1, b + 1):
            if e10[nodes[a]] + (S[b] - S[a]) > l10[nodes[b]]:
                return None

    # Exact LP dual longest path from 0 to m+1:
    # max(S[m+1], max_{1<=a<=m}(e_a + S[m+1] - S[a]) - min_{1<=b<=m}(l_b - S[b]))
    best = S[m + 1]
    if m > 0:
        max_finish = max(e10[nodes[a]] + (S[m + 1] - S[a]) for a in range(1, m + 1))
        min_start_ub = min(l10[nodes[b]] - S[b] for b in range(1, m + 1))
        if max_finish - min_start_ub > best:
            best = max_finish - min_start_ub
    return best


def exact_duration_edu_recurrence(route: List[int], vrptw: Dict[str, Any]) -> Optional[int]:
    """Our clean-room (E, D, U) recurrence evaluated in Python for direct cross-validation."""
    t10 = vrptw["travel10"]
    e10 = vrptw["e10"]
    l10 = vrptw["l10"]
    if not route:
        return t10[(0, 35)]
    v1 = route[0]
    t = t10[(0, v1)]
    E = max(e10[v1], t)
    if E > l10[v1]:
        return None
    U = l10[v1] - t
    D = max(t, E - U)
    prev = v1
    for v in route[1:]:
        t = t10[(prev, v)]
        E = max(e10[v], E + t)
        if E > l10[v]:
            return None
        U = min(U, l10[v] - (D + t))
        D = max(D + t, E - U)
        prev = v
    t_end = t10[(prev, 35)]
    return max(D + t_end, (E + t_end) - U)


def verify_edu_vs_bellman_ford(vrptw: Dict[str, Any], incumbent_routes: List[List[int]]) -> Dict[str, Any]:
    """Cross-validate (E, D, U) recurrence against exact Bellman-Ford formula on incumbent + 2,000 random routes."""
    inc_sum = 0
    for r in incumbent_routes:
        d_bf = exact_duration_bellman_ford(r, vrptw)
        d_edu = exact_duration_edu_recurrence(r, vrptw)
        require(d_bf is not None and d_bf == d_edu, f"Incumbent route {r} EDU mismatch: bf={d_bf} edu={d_edu}")
        inc_sum += d_bf
    require(inc_sum == 5185, f"Incumbent routes exact duration sum {inc_sum} != 5185")

    rng = random.Random(20261214)
    tested = 0
    feasible_tested = 0
    custs = list(range(1, 35))
    for _ in range(2000):
        k = rng.randint(1, 10)
        r = rng.sample(custs, k)
        d_bf = exact_duration_bellman_ford(r, vrptw)
        d_edu = exact_duration_edu_recurrence(r, vrptw)
        require(d_bf == d_edu, f"Random route {r} EDU vs Bellman-Ford mismatch: bf={d_bf} edu={d_edu}")
        tested += 1
        if d_bf is not None:
            feasible_tested += 1

    return {
        "incumbent_routes_dur10_sum": inc_sum,
        "random_routes_tested": tested,
        "random_feasible_routes_tested": feasible_tested,
        "mismatches": 0,
    }


def run_cpp_dp_replay(
    dp_bin: Path,
    vrptw: Dict[str, Any],
    cert: Dict[str, Any],
    dp_mode: str,
    verbose: bool = False,
    dump_input: Optional[Path] = None,
    threads: int = 6,
    no_bwd: bool = False,
) -> Dict[str, Any]:
    """Invoke clean-room C++20 pricing DP on all leaves using raw-MPS-extracted routing data."""
    t0 = time.perf_counter()
    require(dp_bin.exists(), f"C++20 DP binary not found at {dp_bin}")
    mode_flag = "--ng-prev" if dp_mode == "ng-prev" else "--pure-ng"

    lines: List[str] = []
    lines.append(f"INSTANCE {vrptw['n_customers']} {vrptw['cap10']}")
    for i in range(1, 35):
        lines.append(f"{vrptw['q10'][i]} {vrptw['e10'][i]} {vrptw['l10'][i]}")
    t10 = vrptw["travel10"]
    for u in range(36):
        row_vals = []
        for v in range(36):
            row_vals.append(str(t10.get((u, v), 0)))
        lines.append(" ".join(row_vals))

    leaves = cert["leaves"]
    scale = cert["scale"]
    lines.append(f"LEAVES {len(leaves)}")
    for lf in leaves:
        c = lf["cert"]
        lines.append(f"LEAF {lf['node_id']} {scale} {c['v_row_int']}")
        lines.append(" ".join(str(x) for x in c["pi_int"]))
        lines.append(" ".join(str(x) for x in c["ng_nbr"]))
        brs = lf["branches"]
        lines.append(str(len(brs)))
        for u, v, val in brs:
            lines.append(f"{u} {v} {val}")
        srs = c["sr_cuts"]
        lines.append(str(len(srs)))
        for c1, c2, c3, mu in srs:
            lines.append(f"{c1} {c2} {c3} {mu}")

    payload = "\n".join(lines) + "\n"
    if dump_input is not None:
        dump_input.write_text(payload, encoding="utf-8")
    cmd = [str(dp_bin), mode_flag, "--threads", str(threads)]
    if no_bwd:
        cmd.append("--no-bwd")
    if verbose:
        cmd.append("--verbose")
    proc = subprocess.run(
        cmd,
        input=payload,
        text=True,
        stdout=subprocess.PIPE,
        stderr=(None if verbose else subprocess.PIPE),
        check=False,
    )
    if proc.returncode != 0:
        err_msg = (proc.stderr or "").strip()
        raise RuntimeError(f"REFEREE9A_REJECT: C++20 DP exited rc={proc.returncode}: {err_msg}")

    results_by_id: Dict[int, Dict[str, Any]] = {}
    for line in proc.stdout.splitlines():
        s = line.strip()
        if not s:
            continue
        parts = s.split()
        require(len(parts) == 8 and parts[0] == "RESULT", f"Malformed DP output line: {s}")
        nid = int(parts[1])
        feas = int(parts[2]) == 1
        min_rc = int(parts[3])
        rhs_dual = int(parts[4])
        true_lag = int(parts[5])
        n_gen = int(parts[6])
        n_kept = int(parts[7])
        results_by_id[nid] = {
            "node_id": nid,
            "feasible_route_found": feas,
            "independent_min_rc": min_rc,
            "independent_rhs_dual": rhs_dual,
            "independent_true_lag_lb": true_lag,
            "labels_generated": n_gen,
            "labels_kept": n_kept,
        }

    require(len(results_by_id) == len(leaves), f"DP returned {len(results_by_id)} leaves, expected {len(leaves)}")

    # Strict certification cutoff: exact 0.1-lattice requires strict LB > (incumbent_dur10 - 1) * scale = 5184 * scale
    inc_dur10 = cert["incumbent_dur10"]
    cutoff_scaled = (inc_dur10 - 1) * scale  # 5184 * 1,000,000 = 5,184,000,000

    leaf_reports = []
    worst_true_lb: Optional[int] = None
    for lf in leaves:
        nid = lf["node_id"]
        c = lf["cert"]
        dp_r = results_by_id[nid]
        claimed_lb = c["exact_lb_scaled"]
        claimed_min_rc = c["min_rc_scaled"]
        true_lag = dp_r["independent_true_lag_lb"]

        # 1. Verify certificate did not overclaim dual lower bound vs independent exact DP
        if dp_r["feasible_route_found"]:
            require(
                claimed_lb <= true_lag,
                f"Leaf {nid} FORGED/INFLATED bound: claimed_lb={claimed_lb} > independent true_lag={true_lag} "
                f"(claimed_min_rc={claimed_min_rc}, ind_min_rc={dp_r['independent_min_rc']})",
            )
            # 2. Verify independent exact bound strictly exceeds 518.4 (5184 * scale)
            require(
                true_lag > cutoff_scaled,
                f"Leaf {nid} FAILS optimality cutoff: independent true_lag={true_lag} <= cutoff={cutoff_scaled} "
                f"(ind_min_rc={dp_r['independent_min_rc']}, rhs_dual={dp_r['independent_rhs_dual']})",
            )
            if worst_true_lb is None or true_lag < worst_true_lb:
                worst_true_lb = true_lag

        leaf_reports.append({
            "node_id": nid,
            "depth": lf["depth"],
            "n_forbidden": sum(1 for _, _, val in lf["branches"] if val == 0),
            "n_required": sum(1 for _, _, val in lf["branches"] if val == 1),
            "n_sr_cuts": len(c["sr_cuts"]),
            "v_row_int": c["v_row_int"],
            "claimed_min_rc": claimed_min_rc,
            "independent_min_rc": dp_r["independent_min_rc"],
            "independent_rhs_dual": dp_r["independent_rhs_dual"],
            "claimed_lb_scaled": claimed_lb,
            "independent_true_lag_lb": true_lag,
            "margin_above_cutoff_scaled": true_lag - cutoff_scaled,
            "labels_generated": dp_r["labels_generated"],
            "labels_kept": dp_r["labels_kept"],
            "exact_match_claimed_vs_independent": (claimed_lb == true_lag),
        })

    require(worst_true_lb is not None, "No feasible leaves evaluated")
    require(
        cert.get("worst_leaf_lb_scaled") <= worst_true_lb,
        f"Top-level worst_leaf_lb_scaled={cert.get('worst_leaf_lb_scaled')} > independent worst={worst_true_lb}",
    )
    require(
        cert.get("global_dual_lb_scaled") <= worst_true_lb,
        f"Top-level global_dual_lb_scaled={cert.get('global_dual_lb_scaled')} > independent worst={worst_true_lb}",
    )
    require(worst_true_lb > cutoff_scaled, f"Global worst LB {worst_true_lb} <= cutoff {cutoff_scaled}")

    return {
        "dp_mode": dp_mode,
        "cutoff_scaled": cutoff_scaled,
        "worst_independent_lb_scaled": worst_true_lb,
        "worst_margin_above_518_4_scaled": worst_true_lb - cutoff_scaled,
        "all_16_leaves_strictly_above_518_4": True,
        "exact_match_count": sum(1 for r in leaf_reports if r["exact_match_claimed_vs_independent"]),
        "total_labels_generated": sum(r["labels_generated"] for r in leaf_reports),
        "total_labels_kept": sum(r["labels_kept"] for r in leaf_reports),
        "dp_replay_seconds": time.perf_counter() - t0,
        "leaves": leaf_reports,
    }


def verify_all(
    mps_path: Path,
    sol_path: Path,
    cert_path: Path,
    dp_bin: Path,
    dp_mode: str = "ng-prev",
    verbose: bool = False,
    dump_input: Optional[Path] = None,
    threads: int = 6,
    no_bwd: bool = False,
) -> Dict[str, Any]:
    t_total = time.perf_counter()
    mps = parse_raw_mps_exact(mps_path)
    model = verify_01_lattice_and_extract_vrptw(mps)

    cert_raw = cert_path.read_bytes()
    cert_comp_sha = sha256_bytes(cert_raw)
    if cert_path.suffix == ".gz":
        cert_dec = gzip.decompress(cert_raw)
    else:
        cert_dec = cert_raw
    cert_decomp_sha = sha256_bytes(cert_dec)
    cert = json.loads(cert_dec.decode("utf-8"))

    inc_dur10 = cert.get("incumbent_dur10")
    require(is_strict_int(inc_dur10) and inc_dur10 > 0, f"Invalid incumbent_dur10: {inc_dur10}")
    expected_obj = Fraction(inc_dur10, 10)

    primal = verify_primal_sol_exact(mps, sol_path, expected_obj)
    tree_sr = verify_tree_and_sr_cuts(cert, model["vrptw"], primal["sol_vals"])
    edu_xcheck = verify_edu_vs_bellman_ford(model["vrptw"], cert["incumbent_routes"])
    dp_res = run_cpp_dp_replay(
        dp_bin,
        model["vrptw"],
        cert,
        dp_mode=dp_mode,
        verbose=verbose,
        dump_input=dump_input,
        threads=threads,
        no_bwd=no_bwd,
    )

    primal_out = {k: v for k, v in primal.items() if k != "sol_vals"}
    return {
        "verdict": "SOUND_VERIFIED",
        "python_optimize_flag": sys.flags.optimize,
        "total_seconds": time.perf_counter() - t_total,
        "hashes": {
            "mps_gz_size": mps["compressed_size"],
            "mps_gz_sha256": mps["compressed_sha256"],
            "mps_decompressed_size": mps["decompressed_size"],
            "mps_decompressed_sha256": mps["decompressed_sha256"],
            "cert_gz_size": len(cert_raw),
            "cert_gz_sha256": cert_comp_sha,
            "cert_decompressed_size": len(cert_dec),
            "cert_decompressed_sha256": cert_decomp_sha,
            "sol_gz_size": primal["compressed_size"],
            "sol_gz_sha256": primal["compressed_sha256"],
            "sol_decompressed_size": primal["decompressed_size"],
            "sol_decompressed_sha256": primal["decompressed_sha256"],
        },
        "mps_parse_seconds": mps["parse_seconds"],
        "tu_and_lattice_proof": model["tu_proof"],
        "primal_verification": primal_out,
        "tree_and_sr_verification": tree_sr,
        "edu_vs_bellman_ford_crosscheck": edu_xcheck,
        "dp_replay": dp_res,
    }


def main() -> None:
    repo_root = Path(__file__).resolve().parents[3]
    default_mps = repo_root / "outputs" / "wave13_20261213" / "miplib_open_closer" / "instances" / "neos-3695882-vesdre.mps.gz"
    default_closer = repo_root / "outputs" / "wave17_20261214" / "miplib_closer_b" / "certificates"
    default_sol = default_closer / "neos-3695882-vesdre_exact_518_5.sol.gz"
    default_cert = default_closer / "neos-3695882-vesdre_opt518_5_bcp_cert.json.gz"

    ap = argparse.ArgumentParser(description="Referee #9A Clean-Room Verifier for neos-3695882-vesdre")
    ap.add_argument("--mps", type=Path, default=default_mps)
    ap.add_argument("--sol", type=Path, default=default_sol)
    ap.add_argument("--cert", type=Path, default=default_cert)
    ap.add_argument("--dp-bin", type=Path, default=Path("/tmp/referee9a_exact_dp"))
    ap.add_argument("--mode", choices=["ng-prev", "pure-ng"], default="ng-prev")
    ap.add_argument("--threads", type=int, default=6)
    ap.add_argument("--no-bwd", action="store_true")
    ap.add_argument("--verbose", action="store_true")
    ap.add_argument("--dump-dp-input", type=Path, default=None)
    ap.add_argument("--output-json", type=Path, default=None)
    args = ap.parse_args()

    try:
        report = verify_all(
            args.mps,
            args.sol,
            args.cert,
            args.dp_bin,
            dp_mode=args.mode,
            verbose=args.verbose,
            dump_input=args.dump_dp_input,
            threads=args.threads,
            no_bwd=args.no_bwd,
        )
    except Exception as exc:
        print(f"VERDICT=REJECTED | {exc}", file=sys.stderr)
        sys.exit(1)

    if args.output_json is not None:
        args.output_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    dp = report["dp_replay"]
    print(
        f"VERDICT={report['verdict']} | py_O={report['python_optimize_flag']} | mode={dp['dp_mode']} | "
        f"obj={report['primal_verification']['exact_obj_fraction']} | "
        f"worst_lb={dp['worst_independent_lb_scaled']} (margin=+{dp['worst_margin_above_518_4_scaled']}) | "
        f"exact_leaf_matches={dp['exact_match_count']}/16 | "
        f"dp_sec={dp['dp_replay_seconds']:.2f}s | total_sec={report['total_seconds']:.2f}s"
    )


if __name__ == "__main__":
    main()
