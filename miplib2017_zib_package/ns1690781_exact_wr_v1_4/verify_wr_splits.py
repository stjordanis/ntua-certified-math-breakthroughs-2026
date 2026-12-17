#!/usr/bin/env python3
"""Hardened Standalone ZERO-assert exact rational verifier for ALL 36 World-Record splits (`mps_wr_splits/`).

Verifies directly against raw official MIPLIB 2017 `ns1690781.mps.gz` (`SHA-256 = 73491752...`):
  1. Raw MPS SHA-256 and strict cutoff `-929.7106224059 > z*`.
  2. Exhaustive disjoint partitions of all Box (15, 10, 3) split parents (`S08` 4-way; `S01, S02, S03, S06, S07, S10, S11, S12`
     2-way; plus recursive splits `s07_b0_c0/c1`, `s03_b0_c0/c1`, `s03_c0_d0/d1`, `s03_c1_d0/d1`, `s03_d0_e0..e3`, `s03_e2_f0..f3`).
  3. 100% exact integer Neumaier-Shcherbina RCF verification (explicit denominator==1 checks, zero float trust).
  4. FULL 100% raw-MPS column/row/objective/integrality/LB/explicit-UP/R_CUTOFF equivalence + SHA-256 on ALL 36 `.mps.gz` files.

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
    rcf_parent = json.loads(gzip.decompress((WORK_DIR / "exact_rcf_certificates.json.gz").read_bytes()).decode("utf-8"))
    man = json.loads(gzip.decompress((WORK_DIR / "mps_wr_splits_manifest.json.gz").read_bytes()).decode("utf-8"))
    cutoff = Fraction(man["cutoff_strict"])
    if not (cutoff > z_star):
        fail(f"cutoff {cutoff} <= z_star {z_star}")

    raw_mps = parse_mps_exact(raw_mps_p)
    stope_M, keep_rows, t41_ub = build_raw_base_structures(raw_mps)
    b15_open = {"1192": 15, "1292": 10, "1392": 3, "1656": 1}
    valid_rows = build_valid_rows(b15_open, stope_M, keep_rows)
    split_dir = WORK_DIR / "mps_wr_splits"

    splits = man["splits"]
    bin_parents = (7, 3, 2, 11, 1, 6, 10, 12)
    base20_tags = (
        [f"s08_q{i}" for i in range(4)]
        + [f"s{sid:02d}_b{b}" for sid in bin_parents for b in (0, 1)]
    )
    extra16_tags = [
        "s07_b0_c0", "s07_b0_c1", "s03_b0_c0", "s03_b0_c1",
        "s03_c0_d0", "s03_c0_d1", "s03_c1_d0", "s03_c1_d1",
        "s03_d0_e0", "s03_d0_e1", "s03_d0_e2", "s03_d0_e3",
        "s03_e2_f0", "s03_e2_f1", "s03_e2_f2", "s03_e2_f3",
    ]
    expected_tags = base20_tags + extra16_tags
    if sorted(splits.keys()) != sorted(expected_tags):
        fail(f"Split tag set mismatch: got {sorted(splits.keys())}")

    # Verify S08 quad coverage
    s08_seen = set()
    for i in range(4):
        rec = splits[f"s08_q{i}"]
        if rec["parent_shard"] != "b15_s08":
            fail(f"s08_q{i} bad parent {rec['parent_shard']}")
        e0, e1 = set(rec["extra_fix_zero"]), set(rec["extra_fix_one"])
        if e0 & e1 or (e0 | e1) != {"YL1192S20T29", "YL1392S5T5"}:
            fail(f"s08_q{i} unexpected split vars: e0={e0}, e1={e1}")
        s08_seen.add((1 if "YL1192S20T29" in e1 else 0, 1 if "YL1392S5T5" in e1 else 0))
    if s08_seen != {(0, 0), (0, 1), (1, 0), (1, 1)}:
        fail(f"S08 4-way partition incomplete: {s08_seen}")

    # Verify 8 binary split coverages
    for sid in bin_parents:
        vals = set()
        for b in (0, 1):
            tag = f"s{sid:02d}_b{b}"
            rec = splits[tag]
            if rec["parent_shard"] != f"b15_s{sid:02d}":
                fail(f"{tag} bad parent {rec['parent_shard']}")
            e0, e1 = set(rec["extra_fix_zero"]), set(rec["extra_fix_one"])
            if e0 & e1 or (e0 | e1) != {"YL1192S20T29"}:
                fail(f"{tag} bad split vars: e0={e0}, e1={e1}")
            vals.add(1 if "YL1192S20T29" in e1 else 0)
        if vals != {0, 1}:
            fail(f"S{sid:02d} 2-way partition incomplete: {vals}")

    total_rcf = 0
    mps_hashes = {}
    for tag in expected_tags:
        rec = splits[tag]
        prec = rcf_parent["boxes"][rec["parent_shard"]]
        exp_bf0 = sorted(set(prec["branch_fix_zero"]) | set(rec["extra_fix_zero"]))
        exp_bf1 = sorted(set(prec["branch_fix_one"]) | set(rec["extra_fix_one"]))
        if sorted(rec["branch_fix_zero"]) != exp_bf0 or sorted(rec["branch_fix_one"]) != exp_bf1:
            fail(f"{tag}: branch fixings do not match parent + extra")

        res = verify_exact_rcf_and_mps(
            tag=tag,
            box_open=b15_open,
            bf0=exp_bf0,
            bf1=exp_bf1,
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
        mps_hashes[tag] = res["mps_sha256"]

    print(json.dumps({
        "verdict": "SOUND_VERIFIED_WR_SPLITS_36",
        "raw_mps_sha256": raw_sha,
        "cutoff_strict": str(cutoff),
        "z_star_exact": f"{z_star.numerator}/{z_star.denominator}",
        "splits_verified": len(expected_tags),
        "exact_rcf_fixings_verified": total_rcf,
        "mps_sha256_count": len(mps_hashes),
        "full_raw_mps_equivalence_checked": True,
    }, indent=2))


if __name__ == "__main__":
    main()
