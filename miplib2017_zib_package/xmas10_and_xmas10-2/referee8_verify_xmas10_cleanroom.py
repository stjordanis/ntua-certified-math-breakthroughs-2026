"""Mission 1 Clean-Room Hostile Soundness Referee #8 Verifier for xmas10 & xmas10-2.
100% independent clean-room implementation. ZERO shared code with Wave-15 closer.
ZERO assert statements (safe under both python3 and python3 -O).
Performs:
  1. SHA-256 hashing of raw .mps.gz, decompressed MPS, primal .sol.gz, and dual B&B cert JSON.
  2. Exact fractions.Fraction raw MPS parsing + full induced simple path + R3742 reduction proof.
  3. Exact fractions.Fraction primal verification (0 viols across all rows, exact obj = -497).
  4. Exhaustive exact Boolean truth-table B&B partition completeness proof (192 R3742 states, 0 gaps, 0 overlaps).
  5. Exact pure-int Lagrangian multiplier nonnegativity + const_term + strip weight derivation.
  6. Clean-room C++20 overflow-proof 4-bit broken-profile DP replay on all 10/10 leaves.
"""
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
import json
import os
from pathlib import Path
import subprocess
import sys
import time

SCRIPT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPT_DIR))
import audit_xmas10_step1_mps_primal_bb as step1


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"REFEREE8_REJECTED: {msg}")


def check_int_matrix(mat, rows: int, cols: int, name: str, require_nonneg: bool) -> list[list[int]]:
    must(isinstance(mat, list) and len(mat) == rows, f"{name}: expected {rows} rows")
    out = []
    for r in range(rows):
        row = mat[r]
        must(isinstance(row, list) and len(row) == cols, f"{name}[{r}]: expected {cols} cols")
        out_r = []
        for c in range(cols):
            v = row[c]
            must(type(v) is int, f"{name}[{r}][{c}] must be exact int, got {type(v).__name__}")
            if require_nonneg:
                must(v >= 0, f"{name}[{r}][{c}] = {v} < 0 violates inequality dual nonnegativity!")
            out_r.append(v)
        out.append(out_r)
    return out


def collect_leaves_and_validate_tree(cert: dict, grid: list[list[int]]) -> tuple[dict, list[dict]]:
    part = step1.verify_bb_partition_completeness(cert, grid)
    leaves = []
    def _walk(node):
        t = node["type"]
        if t == "pruned_leaf":
            leaves.append(node)
        elif t == "r3742_split":
            for ch in node["children"]:
                _walk(ch)
        elif t == "binary_cell_split":
            _walk(node["child_0"])
            _walk(node["child_1"])
        else:
            raise RuntimeError(f"REFEREE8_REJECTED: unknown node type {t!r}")
    _walk(cert["tree"])
    return part, leaves


def build_leaf_strip_problems(cert: dict, grid: list[list[int]], leaf: dict) -> tuple[int, list[str]]:
    """Pure-integer exact derivation of const_term and the 2 strip DP inputs from
    raw MPS grid + leaf branch_fixes + leaf multipliers_int.
    Verifies every multiplier sign and cross-equality term against raw MPS R3742."""
    scale = cert["scale"]
    must(type(scale) is int and scale > 0, f"Invalid scale {scale}")
    strips = cert["strips"]
    must(strips == [[0, 15], [16, 29]], f"Unexpected strips {strips}")

    # Verify cross_eqs strictly match raw MPS R3742: x(10,14) + x(14,9) + x(16,12) == 2
    cross_eqs = cert.get("cross_eqs", [])
    must(isinstance(cross_eqs, list), "cross_eqs must be list")
    for eq in cross_eqs:
        must(eq.get("name") == "R3742", f"Unverified cross_eq {eq.get('name')!r}")
        must(eq.get("rhs") == 2, f"R3742 rhs mismatch: {eq.get('rhs')}")
        expected_terms = [[0, 10, 14, 1], [0, 14, 9, 1], [1, 0, 12, 1]]
        must(eq.get("terms") == expected_terms, f"R3742 terms mismatch: {eq.get('terms')}")

    m = leaf["multipliers_int"]
    must(isinstance(m, dict), f"Leaf {leaf['name']}: multipliers_int missing")
    q_mu = check_int_matrix(m["mu"], 1, 30, "mu", require_nonneg=False)[0]
    q_al = check_int_matrix(m["al"], 1, 30, "al", require_nonneg=True)[0]
    q_be = check_int_matrix(m["be"], 1, 30, "be", require_nonneg=True)[0]
    q_g0 = check_int_matrix(m["g0"], 1, 29, "g0", require_nonneg=True)[0]
    q_g1 = check_int_matrix(m["g1"], 1, 29, "g1", require_nonneg=True)[0]
    q_g2 = check_int_matrix(m["g2"], 1, 29, "g2", require_nonneg=True)[0]
    q_g3 = check_int_matrix(m["g3"], 1, 29, "g3", require_nonneg=True)[0]
    q_g4 = check_int_matrix(m["g4"], 1, 29, "g4", require_nonneg=True)[0]

    q_cross = m.get("cross_eq_duals", [])
    must(isinstance(q_cross, list) and len(q_cross) == len(cross_eqs), "cross_eq_duals length mismatch")
    for v in q_cross:
        must(type(v) is int, f"cross_eq_dual must be int, got {type(v).__name__}")
    q_cyc = m.get("cycle_duals", [])
    must(isinstance(q_cyc, list) and len(q_cyc) == 0, f"Unexpected cycle_duals: {q_cyc}")

    # Constant term from exact Lagrangian relaxation of valid inequalities/equalities:
    #   + sum_c (al[c] * 1 + be[c] * 1)
    #   + sum_{c=0..28} (3*g0[c] + 2*(g1[c] + g2[c] + g3[c] + g4[c]))
    #   + sum_e rhs_e * cross_eq_dual[e]
    const_term = 0
    for c in range(30):
        const_term += q_al[c] + q_be[c]
    for c in range(29):
        const_term += 3 * q_g0[c] + 2 * (q_g1[c] + q_g2[c] + q_g3[c] + q_g4[c])
    for eq, qv in zip(cross_eqs, q_cross):
        const_term += eq["rhs"] * qv

    # Check cert claimed const_term_scaled (note: we ALWAYS use our recomputed const_term for the bound!)
    must(type(leaf["const_term_scaled"]) is int, "const_term_scaled must be int")
    must(leaf["const_term_scaled"] == const_term,
         f"Leaf {leaf['name']}: const_term_scaled mismatch: cert={leaf['const_term_scaled']} vs recomputed={const_term}")

    # Build strip 0 ([0..15], H=16) and strip 1 ([16..29], H=14)
    fix_grid = [row[:] for row in grid]
    for r, c, v in leaf["branch_fixes"]:
        if fix_grid[r][c] != -1:
            must(fix_grid[r][c] == v, f"Branch fix contradicts raw MPS at ({r},{c})")
        fix_grid[r][c] = v

    # Base cell weights: +scale for every cell (maximizing scale * sum x)
    cw0 = [[scale for _ in range(30)] for _ in range(16)]
    cw1 = [[scale for _ in range(30)] for _ in range(14)]

    # Cross-eq dual contributions: -q * coeff * x
    for eq, qv in zip(cross_eqs, q_cross):
        if qv != 0:
            for si, lr, lc, coef in eq["terms"]:
                if si == 0:
                    cw0[lr][lc] -= qv * coef
                elif si == 1:
                    cw1[lr][lc] -= qv * coef
                else:
                    raise RuntimeError(f"Bad strip index {si}")

    # Seam 15/16 coupling weights:
    # Strip 0 bottom row (lr=15): bot_exit_0(c), bot_block_0(c), x_top(c) = cw0[15][c]
    # Strip 1 top row (lr=0): top_exit_1(c), top_block_1(c), x_bot(c) = cw1[0][c]
    w_bot_exit_0 = [0] * 30
    w_bot_block_0 = [0] * 30
    w_top_exit_1 = [0] * 30
    w_top_block_1 = [0] * 30

    for c in range(30):
        # mu[c] * (top_exit_1(c) - bot_exit_0(c)) == 0
        w_bot_exit_0[c] -= q_mu[c]
        w_top_exit_1[c] += q_mu[c]
        # al[c] * (1 - bot_block_0(c) - x_bot(c)) >= 0
        w_bot_block_0[c] -= q_al[c]
        cw1[0][c] -= q_al[c]
        # be[c] * (1 - x_top(c) - top_block_1(c)) >= 0
        cw0[15][c] -= q_be[c]
        w_top_block_1[c] -= q_be[c]

    for c in range(29):
        # g0: x_top(c) + x_top(c+1) + x_bot(c) + x_bot(c+1) <= 3
        g0 = q_g0[c]
        if g0:
            cw0[15][c] -= g0; cw0[15][c + 1] -= g0
            cw1[0][c] -= g0; cw1[0][c + 1] -= g0
        # g1: bot_exit_0(c) + x_top(c+1) + x_bot(c+1) <= 2
        g1 = q_g1[c]
        if g1:
            w_bot_exit_0[c] -= g1; cw0[15][c + 1] -= g1; cw1[0][c + 1] -= g1
        # g2: top_exit_1(c) + x_top(c+1) + x_bot(c+1) <= 2
        g2 = q_g2[c]
        if g2:
            w_top_exit_1[c] -= g2; cw0[15][c + 1] -= g2; cw1[0][c + 1] -= g2
        # g3: bot_exit_0(c+1) + x_top(c) + x_bot(c) <= 2
        g3 = q_g3[c]
        if g3:
            w_bot_exit_0[c + 1] -= g3; cw0[15][c] -= g3; cw1[0][c] -= g3
        # g4: top_exit_1(c+1) + x_top(c) + x_bot(c) <= 2
        g4 = q_g4[c]
        if g4:
            w_top_exit_1[c + 1] -= g4; cw0[15][c] -= g4; cw1[0][c] -= g4

    # Raw-wall-only exit banning (sound and conservative!):
    # Strip 0 can exit at col c only if raw MPS grid[16][c] != 0.
    # Strip 1 can exit at col c only if raw MPS grid[15][c] != 0.
    bot_exit_ok_0 = [1 if grid[16][c] != 0 else 0 for c in range(30)]
    top_exit_ok_1 = [1 if grid[15][c] != 0 else 0 for c in range(30)]

    def format_strip(H, has_top, has_bot, ep0, ep1, fix_sub, cw_sub,
                     t_ok=None, wt_ex=None, wt_bl=None,
                     b_ok=None, wb_ex=None, wb_bl=None) -> str:
        lines = [f"{H} 30 {has_top} {has_bot} {ep0[0]} {ep0[1]} {ep1[0]} {ep1[1]}"]
        for r in range(H):
            lines.append(" ".join(str(x) for x in fix_sub[r]))
        for r in range(H):
            lines.append(" ".join(str(x) for x in cw_sub[r]))
        if has_top:
            lines.append(" ".join(str(x) for x in t_ok))
            lines.append(" ".join(str(x) for x in wt_ex))
            lines.append(" ".join(str(x) for x in wt_bl))
        if has_bot:
            lines.append(" ".join(str(x) for x in b_ok))
            lines.append(" ".join(str(x) for x in wb_ex))
            lines.append(" ".join(str(x) for x in wb_bl))
        return "\n".join(lines) + "\n"

    s0 = format_strip(
        16, 0, 1, (0, 0), (-1, -1),
        fix_grid[0:16], cw0,
        b_ok=bot_exit_ok_0, wb_ex=w_bot_exit_0, wb_bl=w_bot_block_0,
    )
    s1 = format_strip(
        14, 1, 0, (13, 29), (-1, -1),
        fix_grid[16:30], cw1,
        t_ok=top_exit_ok_1, wt_ex=w_top_exit_1, wt_bl=w_top_block_1,
    )
    return const_term, [s0, s1]


def run_dp_binary(dp_bin: str, payload: str, dp_flag: str) -> dict:
    t0 = time.perf_counter()
    proc = subprocess.run(
        [dp_bin, dp_flag],
        input=payload,
        text=True,
        capture_output=True,
        check=False,
    )
    dt = time.perf_counter() - t0
    must(proc.returncode == 0, f"DP binary exited rc={proc.returncode}, stderr={proc.stderr!r}")
    out = proc.stdout.strip()
    toks = out.split()
    must(len(toks) >= 4 and toks[0] == "OPTIMAL", f"Unexpected DP output: {out!r}")
    val = int(toks[1])
    kv = {}
    for tok in toks[2:]:
        k, v = tok.split("=")
        kv[k] = int(v)
    return {"val": val, "elapsed_sec": round(dt, 3), **kv}


def replay_single_leaf(args: tuple) -> dict:
    idx, leaf_name, const_term, strip_payloads, claimed_strips, claimed_total, dp_bin, dp_flag = args
    t0 = time.perf_counter()
    r0 = run_dp_binary(dp_bin, strip_payloads[0], dp_flag)
    r1 = run_dp_binary(dp_bin, strip_payloads[1], dp_flag)
    total = const_term + r0["val"] + r1["val"]
    dt = time.perf_counter() - t0
    return {
        "idx": idx,
        "name": leaf_name,
        "const_term": const_term,
        "replayed_strips": [r0["val"], r1["val"]],
        "claimed_strips": claimed_strips,
        "replayed_total": total,
        "claimed_total": claimed_total,
        "strip0_meta": r0,
        "strip1_meta": r1,
        "elapsed_sec": round(dt, 3),
    }


def verify_instance(
    mps_path: Path,
    sol_path: Path,
    cert_path: Path,
    dp_bin: str,
    dp_flag: str = "--exact-full-comp",
    workers: int = 4,
    leaf_indices: list[int] | None = None,
    require_exact_strip_match: bool = True,
) -> dict:
    t_all = time.perf_counter()
    cert_sha, cert_bytes = step1.sha256_file(cert_path)
    cert = json.loads(cert_path.read_text(encoding="utf-8"))

    mps = step1.parse_raw_mps_exact(mps_path)
    struct = step1.verify_mps_induced_path_reduction(mps)
    primal = step1.verify_primal_solution_exact(mps, sol_path)
    part, leaves = collect_leaves_and_validate_tree(cert, struct["grid"])

    selected = list(range(len(leaves))) if leaf_indices is None else leaf_indices
    tasks = []
    for idx in selected:
        lf = leaves[idx]
        const_term, payloads = build_leaf_strip_problems(cert, struct["grid"], lf)
        tasks.append((
            idx, lf["name"], const_term, payloads,
            lf["strip_vals_scaled"], lf["total_scaled"], dp_bin, dp_flag,
        ))

    results = []
    if workers <= 1 or len(tasks) == 1:
        for t in tasks:
            r = replay_single_leaf(t)
            results.append(r)
            print(f"  [leaf {r['idx']:2d}] {r['name']}: const={r['const_term']} strips={r['replayed_strips']} "
                  f"tot={r['replayed_total']} (claimed={r['claimed_total']}) "
                  f"nc0={r['strip0_meta']['max_nc']} nc>=9:{r['strip0_meta']['states_nc_ge_9']} "
                  f"peak0={r['strip0_meta']['peak_states']} t={r['elapsed_sec']}s", flush=True)
    else:
        with ProcessPoolExecutor(max_workers=workers) as ex:
            futs = [ex.submit(replay_single_leaf, t) for t in tasks]
            for fut in as_completed(futs):
                r = fut.result()
                results.append(r)
                print(f"  [leaf {r['idx']:2d}] {r['name']}: const={r['const_term']} strips={r['replayed_strips']} "
                      f"tot={r['replayed_total']} (claimed={r['claimed_total']}) "
                      f"nc0={r['strip0_meta']['max_nc']} nc>=9:{r['strip0_meta']['states_nc_ge_9']} "
                      f"peak0={r['strip0_meta']['peak_states']} t={r['elapsed_sec']}s", flush=True)

    results.sort(key=lambda x: x["idx"])
    scale = cert["scale"]
    target_strict = cert["target_strict_scaled"]
    must(target_strict == 498 * scale, f"Unexpected target_strict_scaled {target_strict}")

    worst_total = -1
    worst_name = None
    for r in results:
        if require_exact_strip_match:
            must(r["replayed_strips"] == r["claimed_strips"],
                 f"Leaf {r['name']} strip mismatch: replayed={r['replayed_strips']} vs claimed={r['claimed_strips']}")
            must(r["replayed_total"] == r["claimed_total"],
                 f"Leaf {r['name']} total mismatch: replayed={r['replayed_total']} vs claimed={r['claimed_total']}")
        must(r["replayed_total"] < target_strict,
             f"Leaf {r['name']} FAILS pruning threshold: {r['replayed_total']} >= {target_strict}!")
        if r["replayed_total"] > worst_total:
            worst_total = r["replayed_total"]
            worst_name = r["name"]

    if leaf_indices is None:
        must(worst_total == cert["worst_leaf_scaled"],
             f"Worst leaf mismatch: replayed={worst_total} vs cert={cert['worst_leaf_scaled']}")
        ub_floor = worst_total // scale
        must(ub_floor == 497, f"Expected floor UB 497, got {ub_floor}")
        certified_dual = -ub_floor
        must(certified_dual == -497, f"Dual bound {certified_dual} != -497")
        must(Fraction(primal["exact_obj"]) == Fraction(certified_dual),
             f"Primal {primal['exact_obj']} != Dual {certified_dual}")

    return {
        "python_optimize_flag": sys.flags.optimize,
        "mps_name": mps["name"],
        "mps_gz_sha256": mps["gz_sha256"],
        "mps_raw_sha256": mps["raw_sha256"],
        "sol_sha256": primal["sol_sha256"],
        "cert_sha256": cert_sha,
        "dp_flag": dp_flag,
        "primal": primal,
        "bb_partition": part,
        "leaves_verified": len(results),
        "worst_leaf_name": worst_name,
        "worst_leaf_scaled": worst_total,
        "worst_leaf_rational": f"{worst_total}/{scale}",
        "certified_global_opt": -497 if leaf_indices is None else None,
        "leaf_results": results,
        "elapsed_sec": round(time.perf_counter() - t_all, 3),
        "status": "SOUND_VERIFIED" if leaf_indices is None else "PARTIAL_LEAVES_PASSED",
    }


def main() -> None:
    import argparse
    ap = argparse.ArgumentParser(description="Referee #8 Clean-Room Verifier for xmas10 & xmas10-2")
    ap.add_argument("--instance", choices=["xmas10", "xmas10-2"], default="")
    ap.add_argument("--mps", default="", help="Path to raw xmas10.mps.gz or xmas10-2.mps.gz")
    ap.add_argument("--sol", default="", help="Path to exact primal .sol.gz")
    ap.add_argument("--dp-bin", default="./referee8_dp")
    ap.add_argument("--dp-flag", choices=["--exact-full-comp", "--sat-sentinel"], default="--exact-full-comp")
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--leaves", default="", help="Optional comma-separated leaf indices for pilot test")
    ap.add_argument("--cert", default=str(SCRIPT_DIR / "xmas10_and_xmas10_2_opt497_bb_cert.json"))
    ap.add_argument("--out-json", default="")
    args = ap.parse_args()

    if args.mps and args.sol:
        mps_path = Path(args.mps)
        sol_path = Path(args.sol)
        inst_label = args.instance or mps_path.name.replace(".mps.gz", "")
    elif args.instance == "xmas10":
        mps_path = Path(args.mps) if args.mps else Path("xmas10.mps.gz")
        sol_path = Path(args.sol) if args.sol else (SCRIPT_DIR / "xmas10_sol2_497.sol.gz")
        inst_label = "xmas10"
    elif args.instance == "xmas10-2":
        mps_path = Path(args.mps) if args.mps else Path("xmas10-2.mps.gz")
        sol_path = Path(args.sol) if args.sol else (SCRIPT_DIR / "xmas10-2_exact_497.sol.gz")
        inst_label = "xmas10-2"
    else:
        raise SystemExit("Provide either --mps and --sol, or --instance {xmas10,xmas10-2}")
    cert_path = Path(args.cert)
    leaf_idxs = [int(x) for x in args.leaves.split(",") if x.strip()] if args.leaves else None

    res = verify_instance(mps_path, sol_path, cert_path, args.dp_bin, args.dp_flag, args.workers, leaf_idxs)
    if args.out_json:
        Path(args.out_json).write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(f"FINAL_STATUS={res['status']} instance={inst_label} opt_flag={sys.flags.optimize} "
          f"worst={res['worst_leaf_rational']} ({res['worst_leaf_name']}) elapsed={res['elapsed_sec']}s")


if __name__ == "__main__":
    main()
