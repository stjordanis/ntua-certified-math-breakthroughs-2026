#!/usr/bin/env python3
"""Hardened Standalone ZERO-assert exact rational verifier for `b16_r0_a0..a3` and `b16_r1_a0..a3`
directly against raw official MIPLIB 2017 `ns1690781.mps.gz`.

Checks exhaustive 4/4 partitions, exact integer Neumaier-Shcherbina RCF (explicit denominator==1),
and FULL 100% raw-MPS column/row/objective/integrality/LB/explicit-UP/R_CUTOFF equivalence on all 8 MPS files.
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
    man = json.loads(gzip.decompress((WORK_DIR / "mps_b16_r0_r1_4way_manifest.json.gz").read_bytes()).decode("utf-8"))
    cutoff = Fraction(man["cutoff_strict"])
    if not (cutoff > z_star):
        fail("cutoff <= z_star")

    raw_mps = parse_mps_exact(raw_mps_p)
    stope_M, keep_rows, t41_ub = build_raw_base_structures(raw_mps)
    b16_open = {"1192": 16, "1292": 10, "1392": 3, "1656": 1}
    valid_rows = build_valid_rows(b16_open, stope_M, keep_rows)
    r_dir = WORK_DIR / "mps_b16_r0_r1_4way"

    parent_reqs = {
        "b16_q0_r0": (
            {"YL1192S20T30", "YL1392S15T3", "YL1192S13T30", "YL1192S20T29", "YL1192S20T31", "YL1192S20T28"},
            set(),
            ["YL1656S2T30", "YL1392S5T5"],
            "b16_r0",
        ),
        "b16_q0_r1": (
            {"YL1192S20T30", "YL1392S15T3", "YL1192S13T30", "YL1192S20T29", "YL1192S20T31"},
            {"YL1192S20T28"},
            ["YL1192S16T30", "YL1656S2T30"],
            "b16_r1",
        ),
    }

    total_rcf = 0
    for pname, (req0, req1, svars, pref) in parent_reqs.items():
        seen = set()
        for aid in range(4):
            tag = f"{pref}_a{aid}"
            rec = man["branches"][tag]
            if rec["parent"] != pname or rec["split_vars"] != svars:
                fail(f"{tag}: parent/split_vars mismatch")
            pair = tuple(int(v) for v in rec["split_vals"])
            if pair in seen or pair[0] not in (0, 1) or pair[1] not in (0, 1):
                fail(f"{tag}: invalid/dup pair {pair}")
            seen.add(pair)
            bf0, bf1 = set(rec["branch_fix_zero"]), set(rec["branch_fix_one"])
            if not req0.issubset(bf0) or not req1.issubset(bf1) or (bf0 & bf1):
                fail(f"{tag}: branch fixings mismatch")
            for sv, sval in zip(svars, pair):
                if sval == 0 and sv not in bf0:
                    fail(f"{tag}: missing {sv}=0")
                if sval == 1 and sv not in bf1:
                    fail(f"{tag}: missing {sv}=1")

            res = verify_exact_rcf_and_mps(
                tag=tag,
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
        if seen != {(0, 0), (0, 1), (1, 0), (1, 1)}:
            fail(f"Incomplete 4-way partition for {pname}")

    print(json.dumps({
        "verdict": "SOUND_VERIFIED_B16_R0_R1_8LEAVES",
        "raw_mps_sha256": raw_sha,
        "partitions": {
            "b16_q0_r0": "4/4 ((YL1656S2T30, YL1392S5T5) in {0,1}^2)",
            "b16_q0_r1": "4/4 ((YL1192S16T30, YL1656S2T30) in {0,1}^2)",
        },
        "exact_rcf_fixings_verified": total_rcf,
        "full_raw_mps_equivalence_checked": True,
    }, indent=2))


if __name__ == "__main__":
    main()
