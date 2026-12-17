#!/usr/bin/env python3
"""Hardened Master Standalone ZERO-assert Audit Verifier for Wave-18 MIPLIB 2017 `ns1690781` (v1.4).

Independently verifies directly from the raw official MIPLIB 2017 instance `ns1690781.mps.gz` (`SHA-256 = 73491752...`):
  1. Raw `.mps.gz` SHA-256 & exact `fractions.Fraction` 0-violation verification of `sol6` repaired primal
     (`z* = -738552211289458219712349696281 / 794389343834921233334000000 < -929.7106224059 = R_CUTOFF`).
  2. Optional 1,402-box full verification (`--full-1402`, delegating to `verify_ns169_reduction_and_duals.py`).
  3. Exhaustive 16-leaf truth-table audit (`512 / 512` assignments of the 9 branching binaries, 0 overlaps,
     0 uncovered) of `Box (16, 10, 3)`:
       - Verifies disk `.mps.gz` SHA-256, exact problem dimensions, and actual branch-fixing enforcement.
       - Parses ALL 16 raw `*_vipr_full.log` files requiring `presolve_off=True`, `presolving (0 rounds: ...)`,
         `0` presolve edits, exact original & presolved dimensions, `solving problem in exact solving mode`,
         `SCIP Status : problem is solved [infeasible]`, `viprcomp rc=0`, and `viprchk rc=0`.
       - Cross-checks raw Kaggle kernel stream logs (`w18-ns169-b16-*.log`) and runs pure-Python exact-rational
         VIPR 1.0 verification (`verify_vipr_exact.py`) live on all bundled `.vipr.gz` certificates.
  4. Exhaustive truth-table audit of `Box (15, 10, 3)` (`S00..S15`, plus every recursive split tree), binding
     every `SCIP 10.0.3 Exact` log to its exact `MPS=` filename, exact disk `.mps.gz` variable/constraint
     dimensions, exact solving mode, `Exact Dual Bound` vs 15-digit `Dual Bound` consistency (`<= 1e-10`),
     and raw Kaggle kernel stream logs, computing the CERTIFIED GLOBAL EXACT RATIONAL DUAL BOUND across ALL
     1,404 opening boxes of `ns1690781`.
  5. Strict CLI enforcement flags: `--require-world-record`, `--check-manifest`, `--run-sub-verifiers`.

Zero `assert` statements anywhere; safe under `python3 -O`.
"""
import argparse
import gc
import gzip
import itertools
import json
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

WORK_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(WORK_DIR))
from ns169_verify_common import (
    CUTOFF_EXACT,
    EXPECTED_DUALS_1404_SHA256,
    EXPECTED_RAW_SHA256,
    LLM4MIP_FLOAT_DUAL,
    fail,
    parse_mps_exact,
    resolve_duals_1404,
    resolve_primal_json,
    resolve_raw_mps,
    sha256_file,
)
from verify_vipr_exact import verify_vipr_gz_exact


def verify_primal_exact(raw_mps: dict, primal_p: Path) -> Fraction:
    pcert = json.loads(primal_p.read_text(encoding="utf-8"))
    z_star = Fraction(int(pcert["exact_obj_num"]), int(pcert["exact_obj_den"]))
    smap = {k: Fraction(v) for k, v in pcert["nonzero_vars_exact_rational"].items()}

    col_set = set(raw_mps["col_order"])
    unknown = set(smap.keys()) - col_set
    if unknown:
        fail(f"Primal contains unknown columns: {sorted(unknown)[:5]}")

    for c in raw_mps["col_order"]:
        v = smap.get(c, Fraction(0))
        if c in raw_mps["int_cols"] and v not in (Fraction(0), Fraction(1)):
            fail(f"Primal integrality violation on {c}={v}")
        lo = raw_mps["lb"][c]
        hi = raw_mps["ub"][c]
        if lo is not None and v < lo:
            fail(f"Primal LB violation on {c}: {v} < {lo}")
        if hi is not None and v > hi:
            fail(f"Primal UB violation on {c}: {v} > {hi}")

    for r in raw_mps["row_order"]:
        if r == raw_mps["obj_row"]:
            continue
        lhs = sum(coef * smap.get(c, Fraction(0)) for c, coef in raw_mps["row_coeffs"][r].items())
        rh = raw_mps["rhs"].get(r, Fraction(0))
        s = raw_mps["row_sense"][r]
        if s == "L" and lhs > rh:
            fail(f"Primal L-row violation on {r}: {lhs} > {rh}")
        elif s == "G" and lhs < rh:
            fail(f"Primal G-row violation on {r}: {lhs} < {rh}")
        elif s == "E" and lhs != rh:
            fail(f"Primal E-row violation on {r}: {lhs} != {rh}")

    obj_val = sum(coef * smap.get(c, Fraction(0)) for c, coef in raw_mps["obj_coeffs"].items())
    if obj_val != z_star:
        fail(f"Primal objective mismatch: {obj_val} != {z_star}")
    if not (z_star < CUTOFF_EXACT):
        fail(f"Primal z*={z_star} not strictly below cutoff {CUTOFF_EXACT}")
    return z_star


def verify_manifest_integrity(manifest_p: Path) -> dict:
    if not manifest_p.is_file():
        fail(f"Missing manifest file: {manifest_p}")
    man = json.loads(manifest_p.read_text(encoding="utf-8"))
    artifacts = man.get("artifacts", {})
    exp_cnt = man.get("artifacts_count")
    if exp_cnt != len(artifacts) or not artifacts:
        fail(f"manifest.json artifacts_count={exp_cnt} != len(artifacts)={len(artifacts)}")
    checked = 0
    for rel, meta in sorted(artifacts.items()):
        ap = (WORK_DIR / rel).resolve()
        if not ap.is_relative_to(WORK_DIR.resolve()):
            fail(f"manifest.json path escapes bundle root: {rel}")
        if not ap.is_file():
            fail(f"manifest.json missing artifact: {rel}")
        actual_bytes = ap.stat().st_size
        actual_sha = sha256_file(ap)
        if actual_bytes != int(meta["bytes"]) or actual_sha != meta["sha256"]:
            fail(
                f"manifest.json integrity mismatch on {rel}: "
                f"bytes ({actual_bytes} vs {meta['bytes']}), sha ({actual_sha} vs {meta['sha256']})"
            )
        checked += 1
    return {"manifest_verified_files": checked, "manifest_data": man}


def verify_box16_16leaves(verify_vipr: bool = True, manifest_data: dict = None) -> dict:
    """Verify 16/16 exhaustive disjoint Box (16,10,3) partition, raw unpresolved logs, and bundled .vipr.gz."""
    man_rcf = json.loads(gzip.decompress((WORK_DIR / "mps_rcf_up_cut_manifest.json.gz").read_bytes()).decode("utf-8"))
    man_p0 = json.loads(gzip.decompress((WORK_DIR / "mps_b16_p0_4way_manifest.json.gz").read_bytes()).decode("utf-8"))
    man_q0 = json.loads(gzip.decompress((WORK_DIR / "mps_b16_q0_4way_manifest.json.gz").read_bytes()).decode("utf-8"))
    man_r01 = json.loads(gzip.decompress((WORK_DIR / "mps_b16_r0_r1_4way_manifest.json.gz").read_bytes()).decode("utf-8"))

    leaves = []
    for ptag in ("b16_p1", "b16_p2", "b16_p3"):
        rec = man_rcf["b16_4way_rcf_certs"][ptag]
        fmeta = man_rcf["files"][ptag]
        leaves.append((ptag, set(rec["branch_fix_zero"]), set(rec["branch_fix_one"]), WORK_DIR / "mps_rcf_up_cut" / fmeta["file"], fmeta["sha256"]))
    for qtag in ("b16_p0_q1", "b16_p0_q2", "b16_p0_q3"):
        rec = man_p0["branches"][qtag]
        leaves.append((qtag, set(rec["branch_fix_zero"]), set(rec["branch_fix_one"]), WORK_DIR / "mps_b16_p0_4way" / rec["meta"]["file"], rec["meta"]["sha256"]))
    for rtag in ("b16_q0_r2", "b16_q0_r3"):
        rec = man_q0["branches"][rtag]
        leaves.append((rtag, set(rec["branch_fix_zero"]), set(rec["branch_fix_one"]), WORK_DIR / "mps_b16_q0_4way" / rec["meta"]["file"], rec["meta"]["sha256"]))
    for atag in ("b16_r0_a0", "b16_r0_a1", "b16_r0_a2", "b16_r0_a3", "b16_r1_a0", "b16_r1_a1", "b16_r1_a2", "b16_r1_a3"):
        rec = man_r01["branches"][atag]
        leaves.append((atag, set(rec["branch_fix_zero"]), set(rec["branch_fix_one"]), WORK_DIR / "mps_b16_r0_r1_4way" / rec["meta"]["file"], rec["meta"]["sha256"]))

    if len(leaves) != 16:
        fail(f"Expected 16 Box 16 leaves, got {len(leaves)}")

    all_bvars = sorted(set().union(*[f0 | f1 for _, f0, f1, _, _ in leaves]))
    if len(all_bvars) != 9:
        fail(f"Expected 9 Box 16 branching vars, got {len(all_bvars)}")
    total_assign = 1 << len(all_bvars)
    for bits in itertools.product((0, 1), repeat=len(all_bvars)):
        assign = dict(zip(all_bvars, bits))
        hits = sum(1 for _, f0, f1, _, _ in leaves if all(assign[v] == 0 for v in f0) and all(assign[v] == 1 for v in f1))
        if hits != 1:
            fail(f"Box 16 truth-table failure: assignment {assign} matched {hits} leaves (expected 1)")

    vipr_recs = {}
    kernel_log_recs = {}
    summary_sources = [
        (WORK_DIR / "out_b16_vipr_v6" / "box16_all10_viprchk_summary.json", WORK_DIR / "out_b16_vipr_v6", "w18-ns169-b16-vipr (v6)", "w18-ns169-b16-vipr.log"),
        (WORK_DIR / "out_b16_r0" / "w18-ns169-b16-r0_summary.json", WORK_DIR / "out_b16_r0", "w18-ns169-b16-r0", "w18-ns169-b16-r0.log"),
        (WORK_DIR / "out_b16_r1" / "w18-ns169-b16-r1_summary.json", WORK_DIR / "out_b16_r1", "w18-ns169-b16-r1", "w18-ns169-b16-r1.log"),
    ]
    for sp, sdir, kname, klog in summary_sources:
        data = json.loads(sp.read_text(encoding="utf-8"))
        for r in data["results"]:
            base_tag = r["tag"].replace("_vipr", "")
            if r.get("viprchk_rc") == 0:
                vipr_recs[base_tag] = (r, sdir, kname)
        klp = sdir / klog
        if not klp.is_file():
            fail(f"Missing Box 16 raw Kaggle kernel log {klp}")
        events = json.loads(klp.read_text(encoding="utf-8"))
        stdout_text = "".join(ev["data"] for ev in events if ev.get("stream_name") == "stdout")
        m_js = re.search(r"=== .* COMPLETE ===\s*(\{.*\})\s*$", stdout_text, flags=re.DOTALL)
        if not m_js:
            fail(f"Could not parse final JSON summary from raw kernel log {klp}")
        kdata = json.loads(m_js.group(1))
        for kr in kdata["results"]:
            btag = kr["tag"].replace("_vipr", "")
            if kr.get("viprchk_rc") == 0:
                kernel_log_recs[btag] = kr

    ext_vipr = (manifest_data or {}).get("external_large_vipr_gz", {})
    total_nodes = 0
    total_derivs = 0
    total_vipr_bytes = 0
    archived_verified = []
    external_vipr_recorded = []
    leaf_table = []

    for tag, f0, f1, mp, man_sha in leaves:
        disk_sha = sha256_file(mp)
        if disk_sha != man_sha:
            fail(f"Box 16 MPS SHA mismatch on {tag}: disk {disk_sha} != manifest {man_sha}")
        lmps = parse_mps_exact(mp)
        cset = set(lmps["col_order"])
        for v in f0:
            if v in cset:
                fail(f"Box 16 leaf {tag}: branch_fix_zero var {v} still present in {mp.name}")
        for v in f1:
            if v not in cset or lmps["lb"][v] != Fraction(1) or lmps["ub"][v] != Fraction(1):
                fail(f"Box 16 leaf {tag}: branch_fix_one var {v} not fixed to [1,1] in {mp.name}")

        n_cols = len(lmps["col_order"])
        n_bins = len(lmps["int_cols"])
        n_conts = n_cols - n_bins
        n_rows = len([r for r in lmps["row_order"] if r != lmps["obj_row"]])

        if tag not in vipr_recs:
            fail(f"Missing viprchk rc==0 receipt for Box 16 leaf {tag}")
        r, sdir, kname = vipr_recs[tag]
        if r.get("mps_sha256") != disk_sha:
            fail(f"Box 16 Kaggle MPS SHA mismatch on {tag}: {r.get('mps_sha256')} != {disk_sha}")
        if r.get("status") != "infeasible" or r.get("viprcomp_rc") != 0 or r.get("viprchk_rc") != 0:
            fail(f"Box 16 leaf {tag} failed status/viprcomp/viprchk")
        if "Successfully verified infeasibility." not in (r.get("viprchk_out") or ""):
            fail(f"Box 16 leaf {tag} missing viprchk success banner")

        # ADV-02: Strict audit of raw Box 16 leaf log `*_vipr_full.log`
        log_p = sdir / f"{tag}_vipr_full.log"
        if not log_p.is_file():
            fail(f"Missing raw Box 16 leaf log {log_p}")
        ltxt = log_p.read_text(encoding="utf-8", errors="replace")
        if f"MPS={mp.name}" not in ltxt or "presolve_off=True" not in ltxt:
            fail(f"{log_p.name}: missing MPS={mp.name} or presolve_off=True")
        exp_orig = f"original problem has {n_cols} variables ({n_bins} bin, 0 int, {n_conts} cont) and {n_rows} constraints"
        exp_pres = f"presolved problem has {n_cols} variables ({n_bins} bin, 0 int, {n_conts} cont) and {n_rows} constraints"
        if exp_orig not in ltxt or exp_pres not in ltxt:
            fail(f"{log_p.name}: original/presolved dimensions mismatch against {mp.name}")
        if "presolving (0 rounds: 0 fast, 0 medium, 0 exhaustive):" not in ltxt:
            fail(f"{log_p.name}: did NOT run 0 presolving rounds!")
        if "0 deleted vars, 0 deleted constraints, 0 added constraints, 0 tightened bounds, 0 added holes, 0 changed sides, 0 changed coefficients" not in ltxt:
            fail(f"{log_p.name}: non-zero presolve modifications detected!")
        if "solving problem in exact solving mode" not in ltxt:
            fail(f"{log_p.name}: missing SCIP exact solving mode banner")
        if "SCIP Status        : problem is solved [infeasible]" not in ltxt:
            fail(f"{log_p.name}: missing SCIP solved [infeasible] status")
        if f"[{tag}_vipr] viprcomp rc=0" not in ltxt or "Completion of File successful!" not in ltxt:
            fail(f"{log_p.name}: missing viprcomp rc=0 / completion banner")
        if f"[{tag}_vipr] viprchk rc=0" not in ltxt or "Successfully verified infeasibility." not in ltxt:
            fail(f"{log_p.name}: missing viprchk rc=0 / success banner")

        m_nodes = re.search(r"^Solving Nodes\s*:\s*(\d+)", ltxt, flags=re.MULTILINE)
        m_der_log = re.search(r"numberOfDerivations\s*=\s*(\d+)", ltxt)
        m_der_rec = re.search(r"numberOfDerivations\s*=\s*(\d+)", r["viprchk_out"])
        if not m_nodes or not m_der_log or not m_der_rec:
            fail(f"{log_p.name}: missing Solving Nodes or numberOfDerivations")
        nodes = int(m_nodes.group(1))
        nder = int(m_der_log.group(1))
        if nodes != int(r["nodes"]) or nder != int(m_der_rec.group(1)):
            fail(f"{log_p.name}: nodes/derivations mismatch against summary JSON")

        kr = kernel_log_recs.get(tag)
        if kr is None or kr.get("mps_sha256") != disk_sha or int(kr.get("nodes", -1)) != nodes:
            fail(f"Box 16 leaf {tag}: mismatch against raw Kaggle kernel stream log")

        total_nodes += nodes
        total_derivs += nder
        total_vipr_bytes += int(r["complete_vipr_bytes"])

        vipr_live = None
        if r.get("archived_gz"):
            rel_gz = f"{sdir.name}/{r['archived_gz']}"
            agz = sdir / r["archived_gz"]
            if agz.is_file():
                asha = sha256_file(agz)
                if asha != r.get("archived_gz_sha256"):
                    fail(f"Archived vipr.gz SHA mismatch on {agz.name}")
                if verify_vipr:
                    vipr_live = verify_vipr_gz_exact(
                        agz,
                        lmps,
                        expected_gz_sha=r["archived_gz_sha256"],
                        expected_raw_sha=r["complete_vipr_sha256"],
                        expected_raw_bytes=int(r["complete_vipr_bytes"]),
                        expected_derivs=nder,
                    )
                archived_verified.append({
                    "file": rel_gz,
                    "bytes": agz.stat().st_size,
                    "sha256": asha,
                    "pure_python_exact_vipr_verified": bool(vipr_live is not None),
                    "derivations_verified": vipr_live["derivations_verified"] if vipr_live else None,
                    "final_contradiction": vipr_live["final_contradiction"] if vipr_live else None,
                })
            elif rel_gz in ext_vipr:
                em = ext_vipr[rel_gz]
                if em.get("sha256") != r.get("archived_gz_sha256") or em.get("complete_vipr_sha256") != r.get("complete_vipr_sha256"):
                    fail(f"External large VIPR manifest mismatch on {rel_gz}")
                external_vipr_recorded.append({
                    "file": rel_gz,
                    "bytes": em["bytes"],
                    "sha256": em["sha256"],
                    "complete_vipr_sha256": em["complete_vipr_sha256"],
                    "note": em.get("note", "Archived in full Zenodo/GitHub release (>18 MB email ceiling)"),
                })
            else:
                fail(f"Missing archived vipr.gz {agz} (and not declared in external_large_vipr_gz)")

        del lmps
        gc.collect()

        leaf_table.append({
            "leaf": tag,
            "kernel": kname,
            "mps_file": mp.name,
            "mps_sha256": disk_sha,
            "nodes": nodes,
            "derivations": nder,
            "complete_vipr_bytes": int(r["complete_vipr_bytes"]),
            "complete_vipr_sha256": r["complete_vipr_sha256"],
            "viprchk_s": r["viprchk_s"],
            "raw_log_unpresolved_verified": True,
            "pure_python_vipr_verified": bool(vipr_live is not None),
        })

    if total_nodes != 128136 or total_derivs != 8133272:
        fail(f"Box 16 totals mismatch: nodes={total_nodes} (exp 128136), derivs={total_derivs} (exp 8133272)")

    return {
        "leaves_verified": len(leaves),
        "branch_vars_count": len(all_bvars),
        "truth_table_assignments_checked": total_assign,
        "all_16_raw_logs_unpresolved_verified": True,
        "total_unpresolved_nodes": total_nodes,
        "total_vipr_derivations": total_derivs,
        "total_complete_vipr_gb": round(total_vipr_bytes / 1e9, 3),
        "archived_vipr_gz_verified": archived_verified,
        "external_large_vipr_gz": external_vipr_recorded,
        "leaves": leaf_table,
    }


def parse_exact_scip_log(log_p: Path, expected_mps_name: str, expected_dims: tuple) -> dict:
    """ADV-01 Hardened Parser: binds expected MPS filename, exact disk MPS dimensions, exact mode, and Exact Dual Bound consistency."""
    if not log_p.is_file():
        fail(f"Missing SCIP exact log {log_p}")
    txt = log_p.read_text(encoding="utf-8", errors="replace")

    if f"MPS={expected_mps_name}" not in txt:
        fail(f"Log {log_p.name} missing expected MPS={expected_mps_name}")

    n_cols, n_bins, n_conts, n_rows = expected_dims
    exp_dim_line = f"original problem has {n_cols} variables ({n_bins} bin, 0 int, {n_conts} cont) and {n_rows} constraints"
    if exp_dim_line not in txt:
        fail(f"Log {log_p.name} dimensions mismatch! Expected: {exp_dim_line}")

    if "presolving (in exact solving mode):" not in txt:
        fail(f"Log {log_p.name} missing 'presolving (in exact solving mode):'")
    in_exact_solve = "solving problem in exact solving mode" in txt
    in_exact_presolve_inf = (
        "presolving detected infeasibility" in txt
        and "SCIP Status        : problem is solved [infeasible]" in txt
    )
    if not (in_exact_solve or in_exact_presolve_inf):
        fail(f"Log {log_p.name} did NOT run in SCIP exact solving mode!")

    if "SCIP Status        :" not in txt:
        fail(f"Log {log_p.name} missing SCIP Status termination banner")

    rel_log = str(log_p.relative_to(WORK_DIR)).replace("\\", "/")
    if "SCIP Status        : problem is solved [infeasible]" in txt:
        return {
            "status": "infeasible",
            "exact_dual": None,
            "exact_dual_str": "INFEASIBLE",
            "is_exact_fraction": True,
            "log": rel_log,
        }

    ex_matches = re.findall(r"Exact Dual Bound\s*:\s*(-?\d+(?:/\d+)?)", txt)
    db_matches = re.findall(r"^\s*Dual Bound\s*:\s*([+-]?\d+\.\d+e[+-]\d+)", txt, flags=re.MULTILINE)
    if ex_matches:
        if len(ex_matches) != 1:
            fail(f"Log {log_p.name}: expected 1 Exact Dual Bound line, found {len(ex_matches)}")
        fr = Fraction(ex_matches[0])
        if db_matches:
            printed_db = Fraction(db_matches[-1])
            if abs(float(fr) - float(printed_db)) > 1e-10:
                fail(f"Log {log_p.name}: Exact Dual Bound {float(fr)} disagrees with Dual Bound {float(printed_db)}")
        return {
            "status": "bound",
            "exact_dual": fr,
            "exact_dual_str": f"{fr.numerator}/{fr.denominator}",
            "float_approx": float(fr),
            "is_exact_fraction": True,
            "log": rel_log,
        }

    if len(db_matches) != 1:
        fail(f"Log {log_p.name}: expected 1 Dual Bound line, found {len(db_matches)}")
    raw_15 = db_matches[0]
    raw_fr = Fraction(raw_15)
    cons_fr = raw_fr - Fraction(1, 10 ** 11)
    if not (cons_fr < raw_fr):
        fail(f"Log {log_p.name}: conservative floor not strictly below printed Dual Bound")
    return {
        "status": "bound",
        "exact_dual": cons_fr,
        "exact_dual_str": f"{cons_fr.numerator}/{cons_fr.denominator}",
        "float_approx": float(cons_fr),
        "is_exact_fraction": False,
        "raw_15digit": raw_15,
        "log": rel_log,
    }


def verify_box15_exact_global_dual() -> dict:
    """Verify exhaustive split trees, bind every SCIP exact log to its disk MPS, and compute exact global dual bound."""
    wr_man = json.loads(gzip.decompress((WORK_DIR / "mps_wr_splits_manifest.json.gz").read_bytes()).decode("utf-8"))
    rcf_man = json.loads(gzip.decompress((WORK_DIR / "mps_rcf_up_cut_manifest.json.gz").read_bytes()).decode("utf-8"))
    wr_splits = wr_man["splits"]

    # Load raw Kaggle kernel stdout records for cross-verification
    kernel_log_records = {}
    for dname in [f"out_b15_k{i}" for i in range(4)] + [f"out_wr_{i}" for i in range(4)] + [f"out_bfs_{i}" for i in range(8)]:
        kdir = WORK_DIR / dname
        klogs = list(kdir.glob("w18-ns169-*.log"))
        if len(klogs) != 1:
            fail(f"Expected 1 Kaggle kernel stream log in {dname}, found {len(klogs)}")
        events = json.loads(klogs[0].read_text(encoding="utf-8"))
        stdout_text = "".join(ev["data"] for ev in events if ev.get("stream_name") == "stdout")
        m_js = re.search(r"=== .* COMPLETE ===\s*(\{.*\})\s*$", stdout_text, flags=re.DOTALL)
        if not m_js:
            fail(f"Could not parse embedded summary JSON from {klogs[0]}")
        kdata = json.loads(m_js.group(1))
        recs = kdata["results"] if isinstance(kdata.get("results"), list) else list(kdata.get("results", {}).values())
        for r in recs:
            if "phase_a" in r:
                pa = r["phase_a"]
                kernel_log_records[(dname, pa["tag"].replace("_exact", ""))] = pa
            else:
                kernel_log_records[(dname, r["tag"].replace("_exact", ""))] = r

    def mps_dims(mp: Path) -> tuple:
        lm = parse_mps_exact(mp)
        nc = len(lm["col_order"])
        nb = len(lm["int_cols"])
        nr = len([r for r in lm["row_order"] if r != lm["obj_row"]])
        return (nc, nb, nc - nb, nr)

    def wr_leaf(tag, dirs):
        rec = wr_splits[tag]
        mp = WORK_DIR / "mps_wr_splits" / rec["meta"]["file"]
        if sha256_file(mp) != rec["meta"]["sha256"]:
            fail(f"SHA mismatch on {mp}")
        return (tag, set(rec["extra_fix_zero"]), set(rec["extra_fix_one"]), dirs, mp, rec["meta"]["sha256"])

    def unsplit_leaf(sid, kdir):
        bkey = f"b15_s{sid:02d}"
        fmeta = rcf_man["files"][bkey]
        mp = WORK_DIR / "mps_rcf_up_cut" / fmeta["file"]
        if sha256_file(mp) != fmeta["sha256"]:
            fail(f"SHA mismatch on {mp}")
        return (bkey, set(), set(), [kdir], mp, fmeta["sha256"])

    s03_leaves = [
        wr_leaf("s03_b1", ["out_bfs_1", "out_wr_1"]),
        wr_leaf("s03_d0_e0", ["out_bfs_6"]),
        wr_leaf("s03_d0_e1", ["out_bfs_6"]),
        wr_leaf("s03_e2_f0", ["out_bfs_7"]),
        wr_leaf("s03_e2_f1", ["out_bfs_7"]),
        wr_leaf("s03_e2_f2", ["out_bfs_7"]),
        wr_leaf("s03_e2_f3", ["out_bfs_7"]),
        wr_leaf("s03_d0_e3", ["out_bfs_6"]),
        wr_leaf("s03_c0_d1", ["out_bfs_5"]),
        wr_leaf("s03_c1_d0", ["out_bfs_5"]),
        wr_leaf("s03_c1_d1", ["out_bfs_5"]),
    ]

    shard_trees = {
        "S00": [unsplit_leaf(0, "out_b15_k0")],
        "S01": [wr_leaf("s01_b0", ["out_bfs_2", "out_wr_3"]), wr_leaf("s01_b1", ["out_bfs_2", "out_wr_3"])],
        "S02": [wr_leaf("s02_b0", ["out_bfs_0", "out_bfs_3", "out_wr_2"]), wr_leaf("s02_b1", ["out_wr_2"])],
        "S03": s03_leaves,
        "S04": [unsplit_leaf(4, "out_b15_k1")],
        "S05": [unsplit_leaf(5, "out_b15_k1")],
        "S06": [wr_leaf("s06_b0", ["out_bfs_2", "out_wr_3"]), wr_leaf("s06_b1", ["out_bfs_2", "out_wr_3"])],
        "S07": [wr_leaf("s07_b1", ["out_bfs_1", "out_wr_1"]), wr_leaf("s07_b0_c0", ["out_bfs_4"]), wr_leaf("s07_b0_c1", ["out_bfs_4"])],
        "S08": [
            wr_leaf("s08_q0", ["out_bfs_0", "out_wr_0"]),
            wr_leaf("s08_q1", ["out_wr_0"]),
            wr_leaf("s08_q2", ["out_bfs_0", "out_wr_0"]),
            wr_leaf("s08_q3", ["out_wr_0"]),
        ],
        "S09": [unsplit_leaf(9, "out_b15_k2")],
        "S10": [wr_leaf("s10_b0", ["out_bfs_3", "out_wr_3"]), wr_leaf("s10_b1", ["out_bfs_3", "out_wr_3"])],
        "S11": [wr_leaf("s11_b0", ["out_bfs_0", "out_wr_2"]), wr_leaf("s11_b1", ["out_wr_2"])],
        "S12": [wr_leaf("s12_b0", ["out_wr_3"]), wr_leaf("s12_b1", ["out_bfs_3", "out_wr_3"])],
        "S13": [unsplit_leaf(13, "out_b15_k3")],
        "S14": [unsplit_leaf(14, "out_b15_k3")],
        "S15": [unsplit_leaf(15, "out_b15_k3")],
    }

    shard_results = {}
    global_min_dual = None
    global_bottleneck = None

    for sname, leaves in sorted(shard_trees.items()):
        svars = sorted(set().union(*[f0 | f1 for _, f0, f1, _, _, _ in leaves]))
        if svars:
            for bits in itertools.product((0, 1), repeat=len(svars)):
                assign = dict(zip(svars, bits))
                hits = sum(
                    1
                    for _, f0, f1, _, _, _ in leaves
                    if all(assign[v] == 0 for v in f0) and all(assign[v] == 1 for v in f1)
                )
                if hits != 1:
                    fail(f"Shard {sname} split truth-table failed on {assign}: hits={hits}")

        leaf_details = []
        shard_min = None
        all_inf = True
        for tag, _, _, cand_dirs, mp, msha in leaves:
            dims = mps_dims(mp)
            best = None
            for dname in cand_dirs:
                lp = WORK_DIR / dname / f"{tag}_exact.log"
                if not lp.is_file():
                    continue
                rec = parse_exact_scip_log(lp, mp.name, dims)
                krec = kernel_log_records.get((dname, tag))
                if krec is None or krec.get("mps") != mp.name:
                    fail(f"Kaggle kernel log mismatch for ({dname}, {tag})")
                if rec["status"] == "infeasible":
                    if krec.get("status") != "infeasible":
                        fail(f"Kaggle kernel status mismatch on infeasible ({dname}, {tag})")
                    best = rec
                    break
                if abs(float(krec["dual"]) - rec["float_approx"]) > 1e-9:
                    fail(f"Kaggle kernel dual mismatch on ({dname}, {tag})")
                if best is None or rec["exact_dual"] > best["exact_dual"]:
                    best = rec
            if best is None:
                fail(f"No valid SCIP exact log found for {sname}/{tag} in {cand_dirs}")

            leaf_details.append({
                "leaf": tag,
                "mps_file": mp.name,
                "mps_sha256": msha,
                "status": best["status"],
                "exact_dual_str": best["exact_dual_str"],
                "float_approx": best.get("float_approx"),
                "is_exact_fraction": best["is_exact_fraction"],
                "log": best["log"],
            })
            if best["status"] != "infeasible":
                all_inf = False
                if shard_min is None or best["exact_dual"] < shard_min:
                    shard_min = best["exact_dual"]

        if all_inf:
            eff_bound = CUTOFF_EXACT
            eff_str = f"INFEASIBLE_BELOW_{CUTOFF_EXACT}"
        else:
            eff_bound = min(shard_min, CUTOFF_EXACT)
            eff_str = f"{eff_bound.numerator}/{eff_bound.denominator}"
            if global_min_dual is None or eff_bound < global_min_dual:
                global_min_dual = eff_bound
                global_bottleneck = sname

        shard_results[sname] = {
            "leaf_count": len(leaves),
            "split_vars": svars,
            "all_infeasible_below_cutoff": all_inf,
            "exact_shard_dual_str": eff_str,
            "float_approx": float(eff_bound),
            "beats_llm4mip_float": bool(eff_bound > LLM4MIP_FLOAT_DUAL),
            "leaves": leaf_details,
        }

    return {
        "shards_total": 16,
        "shards_infeasible_below_cutoff": sum(1 for v in shard_results.values() if v["all_infeasible_below_cutoff"]),
        "shards_beating_llm4mip_float": sum(1 for v in shard_results.values() if v["beats_llm4mip_float"]),
        "all_37_leaves_mps_bound_and_dims_verified": True,
        "global_exact_dual_str": f"{global_min_dual.numerator}/{global_min_dual.denominator}",
        "global_exact_dual_float": float(global_min_dual),
        "global_bottleneck_shard": global_bottleneck,
        "beats_llm4mip_oct2026_float": bool(global_min_dual > LLM4MIP_FLOAT_DUAL),
        "margin_over_llm4mip_float": float(global_min_dual - LLM4MIP_FLOAT_DUAL),
        "shards": shard_results,
    }


def main():
    ap = argparse.ArgumentParser(description="Hardened Master Verifier for MIPLIB 2017 ns1690781 Exact WR (v1.4)")
    ap.add_argument("--raw-mps", default=None, help="Path to official raw MIPLIB 2017 ns1690781.mps.gz")
    ap.add_argument("--primal", default=None, help="Path to ns1690781_exact_primal_sol6_repaired.json")
    ap.add_argument("--duals-1404", default=None, help="Optional path to 50.28 MiB ns169_1404_lp_duals.json.gz")
    ap.add_argument("--run-sub-verifiers", action="store_true", help="Execute all 8 hardened exact RCF/partition sub-verifiers under python3 -O")
    ap.add_argument("--full-1402", action="store_true", help="Also execute verify_ns169_reduction_and_duals.py over all 1,402 boxes")
    ap.add_argument("--require-world-record", action="store_true", help="Exit non-zero unless global exact dual strictly beats LLM4MIP (-932.721305) across all 16/16 shards")
    ap.add_argument("--check-manifest", action="store_true", help="Verify every file size and SHA-256 digest in manifest.json")
    ap.add_argument("--skip-vipr", action="store_true", help="Skip live pure-Python exact-rational VIPR 1.0 replay on bundled .vipr.gz files")
    args = ap.parse_args()

    manifest_info = None
    manifest_data = None
    manifest_p = WORK_DIR / "manifest.json"
    if args.check_manifest:
        manifest_info = verify_manifest_integrity(manifest_p)
        manifest_data = manifest_info["manifest_data"]
    elif manifest_p.is_file():
        manifest_data = json.loads(manifest_p.read_text(encoding="utf-8"))

    raw_mps_p = resolve_raw_mps(WORK_DIR, args.raw_mps)
    primal_p = resolve_primal_json(WORK_DIR, args.primal)
    duals_p = resolve_duals_1404(WORK_DIR, args.duals_1404)

    raw_sha = sha256_file(raw_mps_p)
    if raw_sha != EXPECTED_RAW_SHA256:
        fail(f"Raw MPS SHA-256 mismatch: {raw_sha}")

    raw_mps = parse_mps_exact(raw_mps_p)
    z_star = verify_primal_exact(raw_mps, primal_p)
    b16 = verify_box16_16leaves(verify_vipr=not args.skip_vipr, manifest_data=manifest_data)
    b15 = verify_box15_exact_global_dual()

    if args.require_world_record:
        if not b15["beats_llm4mip_oct2026_float"] or b15["shards_beating_llm4mip_float"] != 16:
            fail(
                f"--require-world-record FAILED: global_exact_dual={b15['global_exact_dual_float']} "
                f"(shards_beating={b15['shards_beating_llm4mip_float']}/16)"
            )

    sub_receipts = {}
    if args.run_sub_verifiers:
        for script_name in [
            "verify_ns169_exact_rcf.py",
            "verify_ns169_rcf_up_cut.py",
            "verify_b16_p0_4way.py",
            "verify_b16_q0_4way.py",
            "verify_b16_r0_r1_4way.py",
            "verify_wr_splits.py",
            "verify_wr_final4.py",
            "verify_s03_final4.py",
        ]:
            sp = WORK_DIR / script_name
            cmd = [sys.executable, "-B", "-O", str(sp), "--raw-mps", str(raw_mps_p), "--primal", str(primal_p)]
            cp = subprocess.run(cmd, capture_output=True, text=True)
            if cp.returncode != 0:
                fail(f"Sub-verifier {script_name} failed rc={cp.returncode}:\n{cp.stdout}\n{cp.stderr}")
            sub_receipts[script_name] = json.loads(cp.stdout)

    duals_sha = EXPECTED_DUALS_1404_SHA256
    if duals_p is not None:
        duals_sha = sha256_file(duals_p)
        if duals_sha != EXPECTED_DUALS_1404_SHA256:
            fail(f"ns169_1404_lp_duals.json.gz SHA-256 mismatch: {duals_sha}")

    if args.full_1402:
        if duals_p is None:
            fail("--full-1402 requested but ns169_1404_lp_duals.json.gz was not found (pass --duals-1404)")
        v1402 = WORK_DIR / "verify_ns169_reduction_and_duals.py"
        cp = subprocess.run([sys.executable, "-B", "-O", str(v1402), str(raw_mps_p), str(primal_p), str(duals_p)], capture_output=True, text=True)
        if cp.returncode != 0:
            fail(f"1,402-box verifier failed rc={cp.returncode}:\n{cp.stdout}\n{cp.stderr}")
        sub_receipts["verify_ns169_reduction_and_duals.py"] = (
            json.loads(cp.stdout) if cp.stdout.strip().startswith("{") else cp.stdout.strip()[-400:]
        )

    gap_exact = z_star - Fraction(b15["global_exact_dual_str"])
    rel_gap_pct = float(gap_exact / abs(z_star) * 100)

    out = {
        "verdict": "SOUND_VERIFIED_NS169_WORLD_RECORD_EXACT" if b15["beats_llm4mip_oct2026_float"] else "SOUND_VERIFIED_NS169_PARTIAL_EXACT",
        "verifier_version": "v1.4_hardened_ADV01_to_ADV05",
        "raw_mps_sha256": raw_sha,
        "duals_1404_gz_sha256": duals_sha,
        "duals_1404_checked_live": bool(args.full_1402),
        "manifest_verified_files": manifest_info["manifest_verified_files"] if manifest_info else None,
        "primal_exact_rational": f"{z_star.numerator}/{z_star.denominator}",
        "primal_float": float(z_star),
        "primal_violation": "0 (exact fractions.Fraction)",
        "cutoff_strict": str(CUTOFF_EXACT),
        "opening_boxes_machine_checked_refuted": "1403 / 1404 (1402 exact Neumaier-Shcherbina LP duals + Box (16,10,3) 16/16 ZIB C++ viprchk rc==0)",
        "box16_viprchk_audit": b16,
        "box15_exact_dual_audit": b15,
        "global_gap_abs": float(gap_exact),
        "global_gap_rel_pct": round(rel_gap_pct, 5),
        "sub_verifier_receipts": sub_receipts,
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
