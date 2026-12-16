#!/usr/bin/env python3
"""Adversarial forgery canary suite for verify_graph40_closure.py (python3 and python3 -O).
ZERO assert statements!
"""
import argparse
import copy
import gzip
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
MPS = Path("graph40-20-1rand.mps.gz")
CERT_DIR = HERE
CERT = HERE / "graph40-20-1rand_opt_neg15_cert.json"
VERIFIER = HERE / "verify_graph40_closure.py"


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def run_ver(mps_path: Path, cert_path: Path, cert_dir: Path, opt_O: bool, verifier: Path = VERIFIER):
    cmd = [sys.executable] + (["-O"] if opt_O else []) + [str(verifier), "--mps", str(mps_path), "--cert", str(cert_path), "--cert-dir", str(cert_dir)]
    p = subprocess.run(cmd, capture_output=True, text=True)
    return p.returncode, (p.stdout + p.stderr).strip().splitlines()[-1] if (p.stdout + p.stderr).strip() else ""


def make_mutated_bundle(td: Path, mut_id: str, cert_src: Path = CERT, cert_dir_src: Path = CERT_DIR):
    cdir = td / "certs"
    cdir.mkdir(parents=True, exist_ok=True)
    cpath = cdir / cert_src.name
    shutil.copy2(cert_src, cpath)
    cert_meta = json.loads(cpath.read_text(encoding="utf-8"))
    for key in ("primal_sol_gz", "dual_cnf_gz", "dual_lrat_gz", "jordansolver_lrat_gz"):
        fname = cert_meta.get(key)
        if fname:
            shutil.copy2(cert_dir_src / fname, cdir / fname)
    cert = json.loads(cpath.read_text(encoding="utf-8"))

    if mut_id == "CLEAN":
        pass
    elif mut_id == "M1_truncate_lrat":
        lp = cdir / cert["dual_lrat_gz"]
        raw = gzip.decompress(lp.read_bytes())
        raw2 = raw[: len(raw) // 2]
        gz2 = gzip.compress(raw2, mtime=0)
        lp.write_bytes(gz2)
        cert["dual_lrat_raw_sha256"] = sha256_bytes(raw2)
        cert["dual_lrat_gz_sha256"] = sha256_bytes(gz2)
    elif mut_id == "M2_corrupt_cnf_clause":
        cp = cdir / cert["dual_cnf_gz"]
        raw = gzip.decompress(cp.read_bytes()).decode("utf-8")
        lines = raw.splitlines(keepends=True)
        lines[-1] = "1 0\n"  # inject bogus unit clause
        raw2 = "".join(lines).encode("utf-8")
        gz2 = gzip.compress(raw2, mtime=0)
        cp.write_bytes(gz2)
        cert["dual_cnf_raw_sha256"] = sha256_bytes(raw2)
        cert["dual_cnf_gz_sha256"] = sha256_bytes(gz2)
    elif mut_id == "M3_claim_opt_neg14":
        cert["opt_exact_integer"] = -14
    elif mut_id == "M4_refute_k17_gap":
        cert["refuted_target_cuts"] = 17
    elif mut_id == "M5_corrupt_primal_var":
        sp = cdir / cert["primal_sol_gz"]
        raw = gzip.decompress(sp.read_bytes()).decode("utf-8")
        lines = raw.splitlines(keepends=True)
        # Flip x#15 from 0 to 1 (violates b_used_;15;)
        lines.append("x#15 1\n")
        raw2 = "".join(lines).encode("utf-8")
        gz2 = gzip.compress(raw2, mtime=0)
        sp.write_bytes(gz2)
        cert["primal_sol_gz_sha256"] = sha256_bytes(gz2)
    elif mut_id == "M6_bad_vertex_order_root":
        cert["vertex_order"][0], cert["vertex_order"][1] = cert["vertex_order"][1], cert["vertex_order"][0]
    elif mut_id == "M7_wrong_mps_sha":
        cert["raw_mps_gz_sha256"] = "0" * 64
    elif mut_id == "M8_corrupt_lrat_hint_id":
        lp = cdir / cert["dual_lrat_gz"]
        raw = gzip.decompress(lp.read_bytes()).decode("utf-8")
        lines = raw.splitlines(keepends=True)
        # Corrupt the last derivation line
        lines[-1] = lines[-1].replace(" 0 ", " 1 0 ", 1)
        raw2 = "".join(lines).encode("utf-8")
        gz2 = gzip.compress(raw2, mtime=0)
        lp.write_bytes(gz2)
        cert["dual_lrat_raw_sha256"] = sha256_bytes(raw2)
        cert["dual_lrat_gz_sha256"] = sha256_bytes(gz2)
    elif mut_id == "M9_corrupt_jordansolver_lrat":
        jlp = cdir / cert["jordansolver_lrat_gz"]
        raw = gzip.decompress(jlp.read_bytes()).decode("utf-8")
        lines = raw.splitlines(keepends=True)
        lines[-1] = lines[-1].replace(" 0 ", " 1 0 ", 1)
        raw2 = "".join(lines).encode("utf-8")
        gz2 = gzip.compress(raw2, mtime=0)
        jlp.write_bytes(gz2)
        cert["jordansolver_lrat_raw_sha256"] = sha256_bytes(raw2)
        cert["jordansolver_lrat_gz_sha256"] = sha256_bytes(gz2)
    else:
        raise ValueError(mut_id)

    cpath.write_text(json.dumps(cert, indent=2), encoding="utf-8")
    return cpath, cdir


def main():
    ap = argparse.ArgumentParser(description="Forged-certificate canary suite for verify_graph40_closure.py")
    ap.add_argument("--mps", type=Path, default=MPS)
    ap.add_argument("--cert-dir", type=Path, default=CERT_DIR)
    ap.add_argument("--cert", type=Path, default=CERT)
    ap.add_argument("--verifier", type=Path, default=VERIFIER)
    ap.add_argument("--out", type=Path, default=None)
    args = ap.parse_args()
    muts = [
        "CLEAN",
        "M1_truncate_lrat",
        "M2_corrupt_cnf_clause",
        "M3_claim_opt_neg14",
        "M4_refute_k17_gap",
        "M5_corrupt_primal_var",
        "M6_bad_vertex_order_root",
        "M7_wrong_mps_sha",
        "M8_corrupt_lrat_hint_id",
        "M9_corrupt_jordansolver_lrat",
    ]
    results = []
    clean_passed = 0
    forged_accepted = 0
    forged_total = 0

    for m in muts:
        for opt_O in (False, True):
            with tempfile.TemporaryDirectory() as td:
                cpath, cdir = make_mutated_bundle(Path(td), m, args.cert, args.cert_dir)
                rc, msg = run_ver(args.mps, cpath, cdir, opt_O, args.verifier)
            mode = "python3 -O" if opt_O else "python3"
            if m == "CLEAN":
                if rc == 0:
                    clean_passed += 1
            else:
                forged_total += 1
                if rc == 0:
                    forged_accepted += 1
            results.append({"mutation": m, "mode": mode, "rc": rc, "diagnostic": msg})
            print(f"[{m:24s} | {mode:10s}] rc={rc} | {msg[:110]}")

    summary = {
        "clean_passed": clean_passed,
        "clean_total": 2,
        "forged_accepted": forged_accepted,
        "forged_rejected": forged_total - forged_accepted,
        "forged_total": forged_total,
        "all_passed": (clean_passed == 2 and forged_accepted == 0),
        "runs": results,
    }
    if args.out is not None:
        args.out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"\nCANARY SCORE: clean={clean_passed}/2, forged_accepted={forged_accepted}/{forged_total}, all_passed={summary['all_passed']}")
    if not summary["all_passed"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
