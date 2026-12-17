#!/usr/bin/env python3
"""Hardened Standalone ZERO-assert exact rational verifier for `s03_c0_d0/d1` and `s03_c1_d0/d1`
directly against raw official MIPLIB 2017 `ns1690781.mps.gz`.

Checks 2-way partitions, exact integer Neumaier-Shcherbina RCF (explicit denominator==1),
and FULL 100% raw-MPS column/row/objective/integrality/LB/explicit-UP/R_CUTOFF equivalence.
Zero `assert` statements; safe under `python3 -O`.
"""
import argparse
import gzip
import json
import sys
from fractions import Fraction
from pathlib import Path

WORK_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(WORK_DIR))
from ns169_verify_common import (
    EXPECTED_RAW_SHA256,
    build_raw_base_structures,
    build_valid_rows,
    fail,
    parse_mps_exact,
    resolve_primal_json,
    resolve_raw_mps,
    sha256_file,
    verify_exact_rcf_and_mps,
)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--raw-mps", default=None)
    ap.add_argument("--primal", default=None)
    args = ap.parse_args()

    raw_mps_p = resolve_raw_mps(WORK_DIR, args.raw_mps)
    primal_p = resolve_primal_json(WORK_DIR, args.primal)

    raw_sha = sha256_file(raw_mps_p)
    if raw_sha != EXPECTED_RAW_SHA256:
        fail("Raw MPS SHA-256 mismatch")
    pcert = json.loads(primal_p.read_text(encoding="utf-8"))
    z_star = Fraction(int(pcert["exact_obj_num"]), int(pcert["exact_obj_den"]))
    rcf_parent = json.loads(gzip.decompress((WORK_DIR / "exact_rcf_certificates.json.gz").read_bytes()).decode("utf-8"))
    man = json.loads(gzip.decompress((WORK_DIR / "mps_wr_splits_manifest.json.gz").read_bytes()).decode("utf-8"))
    cutoff = Fraction(man["cutoff_strict"])
    if not (cutoff > z_star):
        fail("cutoff <= z_star")

    raw_mps = parse_mps_exact(raw_mps_p)
    stope_M, keep_rows, t41_ub = build_raw_base_structures(raw_mps)
    b15_open = {"1192": 15, "1292": 10, "1392": 3, "1656": 1}
    valid_rows = build_valid_rows(b15_open, stope_M, keep_rows)
    split_dir = WORK_DIR / "mps_wr_splits"

    prec = rcf_parent["boxes"]["b15_s03"]
    specs = [
        ("s03_b0_c0", {"YL1192S20T29", "YL1192S13T29"}, set(), "YL1656S8T2", "s03_c0"),
        ("s03_b0_c1", {"YL1192S20T29"}, {"YL1192S13T29"}, "YL1392S16T3", "s03_c1"),
    ]
    total_rcf = 0
    for parent_sub, req_e0, req_e1, svar, pref in specs:
        seen = set()
        for dval in (0, 1):
            tag = f"{pref}_d{dval}"
            rec = man["splits"][tag]
            e0, e1 = set(rec["extra_fix_zero"]), set(rec["extra_fix_one"])
            if not req_e0.issubset(e0) or not req_e1.issubset(e1) or (e0 & e1):
                fail(f"{tag}: bad extra fixings")
            v = 1 if svar in e1 else (0 if svar in e0 else -1)
            if v not in (0, 1) or v in seen:
                fail(f"{tag}: invalid/dup {svar} val")
            seen.add(v)

            bf0 = sorted(set(prec["branch_fix_zero"]) | e0)
            bf1 = sorted(set(prec["branch_fix_one"]) | e1)
            if sorted(rec["branch_fix_zero"]) != bf0 or sorted(rec["branch_fix_one"]) != bf1:
                fail(f"{tag}: branch fixings mismatch")

            res = verify_exact_rcf_and_mps(
                tag=tag,
                box_open=b15_open,
                bf0=bf0,
                bf1=bf1,
                rcf_fix0=rec["rcf_fixed_zero"],
                duals_int=rec["duals_int"],
                mps_path=split_dir / rec["meta"]["file"],
                expected_sha=rec["meta"]["sha256"],
                raw_mps=raw_mps,
                stope_M=stope_M,
                t41_ub=t41_ub,
                valid_rows=valid_rows,
                cutoff=cutoff,
                require_cutoff=True,
                require_explicit_up=True,
            )
            total_rcf += res["rcf_verified"]
        if seen != {0, 1}:
            fail(f"Incomplete 2-way partition for {parent_sub}")

    print(json.dumps({
        "verdict": "SOUND_VERIFIED_S03_FINAL4",
        "raw_mps_sha256": raw_sha,
        "splits_verified": ["s03_c0_d0", "s03_c0_d1", "s03_c1_d0", "s03_c1_d1"],
        "exact_rcf_fixings_verified": total_rcf,
        "full_raw_mps_equivalence_checked": True,
    }, indent=2))


if __name__ == "__main__":
    main()
