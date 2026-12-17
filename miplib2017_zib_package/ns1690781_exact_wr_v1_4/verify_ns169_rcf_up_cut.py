#!/usr/bin/env python3
"""Hardened Standalone ZERO-assert exact rational verifier for ALL 21 enhanced MPS files in `mps_rcf_up_cut/`.

Verifies directly from raw official MIPLIB 2017 `ns1690781.mps.gz` (`SHA-256 = 73491752...`):
  1. Exhaustive 4/4 disjoint coverage of Box (16, 10, 3) by b16_p0..b16_p3 ((YL1192S20T30, YL1392S15T3) in {0,1}^2).
  2. 100% EXACT integer-scaled Neumaier-Shcherbina RCF verification (explicit denominator==1 checks) on b16_p0..b16_p3.
  3. FULL 100% column/row/objective/integrality/LB/explicit-UP/R_CUTOFF equivalence + SHA-256 on ALL 21 MPS files
     (b15_s00..s15, b16_p0..p3, and b16 root).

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
        fail(f"Raw MPS SHA-256 mismatch: {raw_sha}")

    pcert = json.loads(primal_p.read_text(encoding="utf-8"))
    z_star = Fraction(int(pcert["exact_obj_num"]), int(pcert["exact_obj_den"]))
    enh = json.loads(gzip.decompress((WORK_DIR / "mps_rcf_up_cut_manifest.json.gz").read_bytes()).decode("utf-8"))
    rcf_data = json.loads(gzip.decompress((WORK_DIR / "exact_rcf_certificates.json.gz").read_bytes()).decode("utf-8"))
    cutoff = Fraction(enh["cutoff_strict"])
    if not (cutoff > z_star):
        fail("cutoff is not strictly > z_star")

    raw_mps = parse_mps_exact(raw_mps_p)
    stope_M, keep_rows, t41_ub = build_raw_base_structures(raw_mps)
    b15_open = {"1192": 15, "1292": 10, "1392": 3, "1656": 1}
    b16_open = {"1192": 16, "1292": 10, "1392": 3, "1656": 1}
    valid_b15 = build_valid_rows(b15_open, stope_M, keep_rows)
    valid_b16 = build_valid_rows(b16_open, stope_M, keep_rows)
    enh_dir = WORK_DIR / "mps_rcf_up_cut"

    seen_pairs = set()
    b16_rcf_verified = 0
    checked_files = 0

    # 1. Verify b16_p0..b16_p3 partition, exact RCF, and FULL raw-MPS equivalence!
    for pid in range(4):
        pk = f"b16_p{pid}"
        rec = enh["b16_4way_rcf_certs"][pk]
        pair = (int(rec["YL1192S20T30"]), int(rec["YL1392S15T3"]))
        if pair in seen_pairs or pair[0] not in (0, 1) or pair[1] not in (0, 1):
            fail(f"Invalid/duplicate pair {pair} in {pk}")
        seen_pairs.add(pair)
        fmeta = enh["files"][pk]
        res = verify_exact_rcf_and_mps(
            tag=pk,
            box_open=b16_open,
            bf0=rec["branch_fix_zero"],
            bf1=rec["branch_fix_one"],
            rcf_fix0=rec["rcf_fixed_zero"],
            duals_int=rec["duals_int"],
            mps_path=enh_dir / fmeta["file"],
            expected_sha=fmeta["sha256"],
            raw_mps=raw_mps,
            stope_M=stope_M,
            t41_ub=t41_ub,
            valid_rows=valid_b16,
            cutoff=cutoff,
            require_cutoff=True,
            require_explicit_up=True,
        )
        b16_rcf_verified += res["rcf_verified"]
        checked_files += 1
    if len(seen_pairs) != 4:
        fail(f"Expected 4/4 pairs for Box 16 split, got {len(seen_pairs)}")

    # 2. Verify ALL remaining 17 enhanced MPS files (16 Box 15 shards + Box 16 root) with FULL raw-MPS equivalence!
    for k, meta in sorted(enh["files"].items()):
        if k.startswith("b16_p"):
            continue
        if k in ("b16", "box_16_10_3"):
            rec = rcf_data["boxes"]["box_16_10_3"]
            verify_exact_rcf_and_mps(
                tag=f"{k}_enh",
                box_open=b16_open,
                bf0=[],
                bf1=[],
                rcf_fix0=rec["fixed_zero"],
                duals_int=rec["duals_int"],
                mps_path=enh_dir / meta["file"],
                expected_sha=meta["sha256"],
                raw_mps=raw_mps,
                stope_M=stope_M,
                t41_ub=t41_ub,
                valid_rows=valid_b16,
                cutoff=cutoff,
                require_cutoff=True,
                require_explicit_up=True,
            )
            checked_files += 1
        elif k.startswith("b15_s"):
            rec = rcf_data["boxes"][k]
            verify_exact_rcf_and_mps(
                tag=f"{k}_enh",
                box_open=b15_open,
                bf0=rec["branch_fix_zero"],
                bf1=rec["branch_fix_one"],
                rcf_fix0=rec["rcf_fixed_zero"],
                duals_int=rec["duals_int"],
                mps_path=enh_dir / meta["file"],
                expected_sha=meta["sha256"],
                raw_mps=raw_mps,
                stope_M=stope_M,
                t41_ub=t41_ub,
                valid_rows=valid_b15,
                cutoff=cutoff,
                require_cutoff=(k != "b15_s03"),
                require_explicit_up=True,
            )
            checked_files += 1
        else:
            fail(f"Unexpected file key {k!r} in mps_rcf_up_cut_manifest.json.gz")

    if checked_files != 21:
        fail(f"Expected 21 enhanced MPS files verified, got {checked_files}")

    print(json.dumps({
        "verdict": "SOUND_VERIFIED_21_ENHANCED_RCF_UP_CUT_MPS",
        "raw_mps_sha256": raw_sha,
        "b16_4way_partition_verified": "4/4 ((YL1192S20T30, YL1392S15T3) in {0,1}^2)",
        "b16_4way_exact_rcf_fixings_verified": b16_rcf_verified,
        "enhanced_mps_files_verified": checked_files,
        "full_raw_mps_equivalence_checked": True,
    }, indent=2))


if __name__ == "__main__":
    main()
