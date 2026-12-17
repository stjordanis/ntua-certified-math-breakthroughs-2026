#!/usr/bin/env python3
"""Hardened Standalone ZERO-assert exact rational verifier for `b16_q0_r0..r3` (4-way split of b16_p0_q0).

Verifies directly against raw official MIPLIB 2017 `ns1690781.mps.gz` (`SHA-256 = 73491752...`):
  - Exhaustive 4/4 coverage of (YL1192S20T31, YL1192S20T28) in {0,1}^2 inside b16_p0_q0.
  - 100% exact integer Neumaier-Shcherbina RCF verification (explicit denominator==1 checks) on every non-empty RCF list.
  - FULL 100% raw-MPS column/row/objective/integrality/LB/explicit-UP/R_CUTOFF equivalence + SHA-256 on all 4 MPS files.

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
    man = json.loads(gzip.decompress((WORK_DIR / "mps_b16_q0_4way_manifest.json.gz").read_bytes()).decode("utf-8"))
    cutoff = Fraction(man["cutoff_strict"])
    if not (cutoff > z_star):
        fail("cutoff <= z_star")

    raw_mps = parse_mps_exact(raw_mps_p)
    stope_M, keep_rows, t41_ub = build_raw_base_structures(raw_mps)
    b16_open = {"1192": 16, "1292": 10, "1392": 3, "1656": 1}
    valid_rows = build_valid_rows(b16_open, stope_M, keep_rows)
    r_dir = WORK_DIR / "mps_b16_q0_4way"
    parent_f0 = {"YL1192S20T30", "YL1392S15T3", "YL1192S13T30", "YL1192S20T29"}

    seen = set()
    total_rcf = 0
    for rid in range(4):
        rk = f"b16_q0_r{rid}"
        rec = man["branches"][rk]
        pair = (int(rec["YL1192S20T31"]), int(rec["YL1192S20T28"]))
        if pair in seen or pair[0] not in (0, 1) or pair[1] not in (0, 1):
            fail(f"Duplicate/invalid pair {pair}")
        seen.add(pair)
        bf0, bf1 = set(rec["branch_fix_zero"]), set(rec["branch_fix_one"])
        if not parent_f0.issubset(bf0):
            fail(f"{rk} missing parent b16_p0_q0 fixings")
        for sv, sval in (("YL1192S20T31", pair[0]), ("YL1192S20T28", pair[1])):
            if (sval == 0 and sv not in bf0) or (sval == 1 and sv not in bf1):
                fail(f"{rk} missing split fixing {sv}={sval}")

        res = verify_exact_rcf_and_mps(
            tag=rk,
            box_open=b16_open,
            bf0=rec["branch_fix_zero"],
            bf1=rec["branch_fix_one"],
            rcf_fix0=rec["rcf_fixed_zero"],
            duals_int=rec["duals_int"],
            mps_path=r_dir / rec["meta"]["file"],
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

    if len(seen) != 4:
        fail("Incomplete 4-way partition")
    print(json.dumps({
        "verdict": "SOUND_VERIFIED_B16_Q0_4WAY",
        "raw_mps_sha256": raw_sha,
        "b16_p0_q0_partition": "4/4 ((YL1192S20T31, YL1192S20T28) in {0,1}^2)",
        "exact_rcf_fixings_verified": total_rcf,
        "full_raw_mps_equivalence_checked": True,
    }, indent=2))


if __name__ == "__main__":
    main()
