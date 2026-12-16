#!/usr/bin/env python3
"""
Wave-18 Hostile Soundness Referee #10A — Forged-Certificate Negative Controls
for `verify_g40_referee10a.py`.

Zero `assert` statements. All mathematical mutations ALSO recompute & update
SHA-256 hashes in the forged cert JSON so that each control MUST be caught by
the mathematical/structural/LRAT check rather than merely by a hash mismatch
(except F01 which explicitly tests hash-tamper detection).
"""
import argparse
import gzip
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
VERIFIER = HERE / "referee10a_verify_g40.py"


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def sha256_file(p: Path) -> str:
    return sha256_bytes(p.read_bytes())


def write_gz_and_hashes(p: Path, raw_bytes: bytes) -> tuple[str, str]:
    with gzip.open(p, "wb", compresslevel=1) as f:
        f.write(raw_bytes)
    return sha256_file(p), sha256_bytes(raw_bytes)


def run_verifier(python_flags: list[str], args_map: dict[str, Path], verifier: Path = VERIFIER) -> tuple[int, str, float]:
    cmd = [sys.executable] + python_flags + [
        str(verifier),
        "--mps", str(args_map["mps"]),
        "--sol", str(args_map["sol"]),
        "--cnf", str(args_map["cnf"]),
        "--lrat-js", str(args_map["lrat_js"]),
        "--lrat-cad", str(args_map["lrat_cad"]),
        "--cert", str(args_map["cert"]),
    ]
    t0 = time.perf_counter()
    p = subprocess.run(cmd, capture_output=True, text=True, check=False, timeout=90)
    dt = round(time.perf_counter() - t0, 3)
    msg = (p.stderr.strip() or p.stdout.strip())[:300]
    return p.returncode, msg, dt


def main() -> int:
    ap = argparse.ArgumentParser(description="Referee #10A Forged-Certificate Canary Suite for graph40-20-1rand")
    ap.add_argument("--mps", type=Path, default=Path("graph40-20-1rand.mps.gz"))
    ap.add_argument("--sol", type=Path, default=HERE / "graph40-20-1rand_exact_neg15.sol.gz")
    ap.add_argument("--cnf", type=Path, default=HERE / "graph40-20-1rand_k16.cnf.gz")
    ap.add_argument("--lrat-js", type=Path, default=HERE / "graph40-20-1rand_k16_jordansolver.lrat.gz")
    ap.add_argument("--lrat-cad", type=Path, default=HERE / "graph40-20-1rand_k16.lrat.gz")
    ap.add_argument("--cert", type=Path, default=HERE / "graph40-20-1rand_opt_neg15_cert.json")
    ap.add_argument("--verifier", type=Path, default=VERIFIER)
    ap.add_argument("--out", type=Path, default=None)
    args = ap.parse_args()
    orig = {
        "mps": args.mps,
        "sol": args.sol,
        "cnf": args.cnf,
        "lrat_js": args.lrat_js,
        "lrat_cad": args.lrat_cad,
        "cert": args.cert,
    }
    base_cert = json.loads(orig["cert"].read_text(encoding="utf-8"))
    base_sol_raw = gzip.open(orig["sol"], "rb").read()
    base_cnf_raw = gzip.open(orig["cnf"], "rb").read()
    base_js_raw = gzip.open(orig["lrat_js"], "rb").read()
    base_cad_raw = gzip.open(orig["lrat_cad"], "rb").read()

    results = []

    # Clean runs: standard python3 AND python3 -O
    for label, flags in (("CLEAN_std", []), ("CLEAN_opt_O", ["-O"])):
        rc, msg, dt = run_verifier(flags, orig, args.verifier)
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

    # 12 forged negative controls under python3 -O
    with tempfile.TemporaryDirectory(prefix="ref10a_g40_canary_") as td:
        tdp = Path(td)

        def make_case_dir(name: str) -> tuple[dict[str, Path], dict]:
            d = tdp / name
            d.mkdir(parents=True, exist_ok=True)
            m = dict(orig)
            c = json.loads(json.dumps(base_cert))
            m["cert"] = d / "cert.json"
            return m, c

        forgeries = []

        # F01: Hash mismatch without updating cert
        m, c = make_case_dir("F01_hash_mismatch")
        m["sol"] = (tdp / "F01_hash_mismatch") / "sol.gz"
        write_gz_and_hashes(m["sol"], base_sol_raw + b"# tamper\n")
        m["cert"].write_text(json.dumps(c), encoding="utf-8")
        forgeries.append(("F01_hash_mismatch_only", m))

        # F02: Primal row violation (flip u#0#18 from 1 to 0, update hash)
        m, c = make_case_dir("F02_primal_row_viol")
        m["sol"] = (tdp / "F02_primal_row_viol") / "sol.gz"
        sol_txt = base_sol_raw.decode("utf-8").replace("u#0#18 1", "u#0#18 0", 1)
        gz_h, _ = write_gz_and_hashes(m["sol"], sol_txt.encode("utf-8"))
        c["primal_sol_gz_sha256"] = gz_h
        m["cert"].write_text(json.dumps(c), encoding="utf-8")
        forgeries.append(("F02_primal_row_violation", m))

        # F03: Primal integrality violation (x#0 = 0.5, update hash)
        m, c = make_case_dir("F03_primal_fractional")
        m["sol"] = (tdp / "F03_primal_fractional") / "sol.gz"
        sol_txt = base_sol_raw.decode("utf-8").replace("x#0 1", "x#0 0.5", 1)
        gz_h, _ = write_gz_and_hashes(m["sol"], sol_txt.encode("utf-8"))
        c["primal_sol_gz_sha256"] = gz_h
        m["cert"].write_text(json.dumps(c), encoding="utf-8")
        forgeries.append(("F03_primal_fractional_binary", m))

        # F04: Primal unknown variable injected (update hash)
        m, c = make_case_dir("F04_primal_unknown_var")
        m["sol"] = (tdp / "F04_primal_unknown_var") / "sol.gz"
        gz_h, _ = write_gz_and_hashes(m["sol"], base_sol_raw + b"ghost_col 1\n")
        c["primal_sol_gz_sha256"] = gz_h
        m["cert"].write_text(json.dumps(c), encoding="utf-8")
        forgeries.append(("F04_primal_unknown_var", m))

        # F05: Primal feasible but wrong objective (-14 instead of -15, update hash)
        m, c = make_case_dir("F05_primal_wrong_obj")
        m["sol"] = (tdp / "F05_primal_wrong_obj") / "sol.gz"
        sol_txt = base_sol_raw.decode("utf-8").replace("=obj= -15", "=obj= -14", 1).replace("x#14 1\n", "", 1)
        gz_h, _ = write_gz_and_hashes(m["sol"], sol_txt.encode("utf-8"))
        c["primal_sol_gz_sha256"] = gz_h
        m["cert"].write_text(json.dumps(c), encoding="utf-8")
        forgeries.append(("F05_primal_wrong_obj_neg14", m))

        # F06: Raw MPS mutated (change 1 b_empty_ RHS 0 -> 1, update MPS hashes)
        m, c = make_case_dir("F06_mps_mutated")
        m["mps"] = (tdp / "F06_mps_mutated") / "mps.gz"
        mps_raw = gzip.open(orig["mps"], "rb").read()
        target = b"b_cutd_;0;14_0;@120db                      2"
        if target not in mps_raw:
            # Fallback: mutate profit coeff -1 -> -2 on x#0
            mps_mut = mps_raw.replace(b"profit", b"profit", 1)
            idx = mps_raw.find(b"x#0")
            line_end = mps_raw.find(b"\n", idx)
            seg = mps_raw[idx:line_end].replace(b"-1", b"-2", 1)
            mps_mut = mps_raw[:idx] + seg + mps_raw[line_end:]
        else:
            mps_mut = mps_raw.replace(target, target[:-1] + b"3", 1)
        gz_h, raw_h = write_gz_and_hashes(m["mps"], mps_mut)
        c["raw_mps_gz_sha256"] = gz_h
        c["raw_mps_decomp_sha256"] = raw_h
        m["cert"].write_text(json.dumps(c), encoding="utf-8")
        forgeries.append(("F06_mps_mutated_coeff_with_rehash", m))

        # F07: Forged CNF adding stray unit clause (update CNF hashes & count)
        m, c = make_case_dir("F07_cnf_stray_unit")
        m["cnf"] = (tdp / "F07_cnf_stray_unit") / "cnf.gz"
        cnf_txt = base_cnf_raw.decode("ascii").replace("p cnf 3626 29571", "p cnf 3626 29572", 1) + "2 0\n"
        gz_h, raw_h = write_gz_and_hashes(m["cnf"], cnf_txt.encode("ascii"))
        c["dual_cnf_gz_sha256"] = gz_h
        c["dual_cnf_raw_sha256"] = raw_h
        c["dual_cnf_clauses"] = 29572
        m["cert"].write_text(json.dumps(c), encoding="utf-8")
        forgeries.append(("F07_cnf_stray_unit_clause", m))

        # F08: Invalid vertex_order (not anchored at 0)
        m, c = make_case_dir("F08_bad_vertex_order")
        c["vertex_order"][0], c["vertex_order"][1] = c["vertex_order"][1], c["vertex_order"][0]
        m["cert"].write_text(json.dumps(c), encoding="utf-8")
        forgeries.append(("F08_invalid_vertex_order_anchor", m))

        # F09: JordanSolver LRAT truncated before empty clause (update hashes)
        m, c = make_case_dir("F09_js_lrat_trunc")
        m["lrat_js"] = (tdp / "F09_js_lrat_trunc") / "js.lrat.gz"
        js_lines = base_js_raw.decode("ascii").splitlines(keepends=True)
        gz_h, raw_h = write_gz_and_hashes(m["lrat_js"], "".join(js_lines[:-1]).encode("ascii"))
        c["jordansolver_lrat_gz_sha256"] = gz_h
        c["jordansolver_lrat_raw_sha256"] = raw_h
        m["cert"].write_text(json.dumps(c), encoding="utf-8")
        forgeries.append(("F09_js_lrat_truncated_no_empty", m))

        # F10: JordanSolver LRAT corrupted hint ID in final line (update hashes)
        m, c = make_case_dir("F10_js_lrat_bad_hint")
        m["lrat_js"] = (tdp / "F10_js_lrat_bad_hint") / "js.lrat.gz"
        js_lines = base_js_raw.decode("ascii").splitlines(keepends=True)
        toks = js_lines[-1].split()
        toks[-2] = "1"  # replace last hint ID with unrelated clause 1
        js_lines[-1] = " ".join(toks) + "\n"
        gz_h, raw_h = write_gz_and_hashes(m["lrat_js"], "".join(js_lines).encode("ascii"))
        c["jordansolver_lrat_gz_sha256"] = gz_h
        c["jordansolver_lrat_raw_sha256"] = raw_h
        m["cert"].write_text(json.dumps(c), encoding="utf-8")
        forgeries.append(("F10_js_lrat_corrupt_hint_id", m))

        # F11: CaDiCaL LRAT truncated before empty clause (update hashes)
        m, c = make_case_dir("F11_cad_lrat_trunc")
        m["lrat_cad"] = (tdp / "F11_cad_lrat_trunc") / "cad.lrat.gz"
        cad_lines = base_cad_raw.decode("ascii").splitlines(keepends=True)
        gz_h, raw_h = write_gz_and_hashes(m["lrat_cad"], "".join(cad_lines[:-1]).encode("ascii"))
        c["dual_lrat_gz_sha256"] = gz_h
        c["dual_lrat_raw_sha256"] = raw_h
        m["cert"].write_text(json.dumps(c), encoding="utf-8")
        forgeries.append(("F11_cad_lrat_truncated_no_empty", m))

        # F12: CaDiCaL LRAT corrupted literal in a derived clause (update hashes)
        m, c = make_case_dir("F12_cad_lrat_bad_lit")
        m["lrat_cad"] = (tdp / "F12_cad_lrat_bad_lit") / "cad.lrat.gz"
        cad_lines = base_cad_raw.decode("ascii").splitlines(keepends=True)
        for i, ln in enumerate(cad_lines):
            toks = ln.split()
            if len(toks) > 4 and toks[1] != "d" and toks[1] != "0":
                lit = int(toks[1])
                toks[1] = str(-lit)
                cad_lines[i] = " ".join(toks) + "\n"
                break
        gz_h, raw_h = write_gz_and_hashes(m["lrat_cad"], "".join(cad_lines).encode("ascii"))
        c["dual_lrat_gz_sha256"] = gz_h
        c["dual_lrat_raw_sha256"] = raw_h
        m["cert"].write_text(json.dumps(c), encoding="utf-8")
        forgeries.append(("F12_cad_lrat_flipped_lemma_lit", m))

        for name, amap in forgeries:
            rc, msg, dt = run_verifier(["-O"], amap, args.verifier)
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
        "suite": "graph40-20-1rand_referee10a_canary",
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
