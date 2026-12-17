#!/usr/bin/env python3
"""Standalone ZERO-assert Pure-Python Exact-Rational VIPR 1.0/1.1 Certificate Verifier.

Independently verifies a gzipped complete VIPR infeasibility certificate (`.vipr.gz`) against its
unpresolved `.mps.gz` subproblem in 100% exact `fractions.Fraction` arithmetic (zero external binaries):
  1. Optional cryptographic SHA-256 & byte-length checks on both `.vipr.gz` and decompressed `.vipr`.
  2. Verbatim match of `VER`, `VAR`, `INT`, `OBJ`, and `CON` (every constraint row multiset and every
     variable bound) against the independently parsed `.mps.gz`.
  3. Verifies `RTP infeas`, `SOL 0`, and EVERY derivation step (`asm`, `lin`, `rnd`, `uns`) down to an
     unconditional contradiction (`0 < 0` / `0 >= 1` / `0 <= -1` / `0 = c != 0`) with empty assumptions.

Zero `assert` statements; safe under `python3 -O`.
"""
import argparse
import gzip
import hashlib
import json
import math
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

WORK_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(WORK_DIR))
from ns169_verify_common import fail, parse_mps_exact, sha256_file


def _normalize_to_le(sense: str, coeffs: dict, rhs: Fraction):
    if sense == "L":
        return coeffs, rhs
    if sense == "G":
        return ({k: -v for k, v in coeffs.items()}, -rhs)
    fail("Cannot normalize E-constraint to LE in uns split")


def _is_absurdity(sense: str, coeffs: dict, rhs: Fraction) -> bool:
    if coeffs:
        return False
    if sense == "L" and rhs < 0:
        return True
    if sense == "G" and rhs > 0:
        return True
    if sense == "E" and rhs != 0:
        return True
    return False


def _dominates(src_sense, src_coeffs, src_rhs, tgt_sense, tgt_coeffs, tgt_rhs) -> bool:
    if _is_absurdity(src_sense, src_coeffs, src_rhs):
        return True
    if src_coeffs != tgt_coeffs:
        return False
    if tgt_sense == "L":
        return src_sense in ("L", "E") and src_rhs <= tgt_rhs
    if tgt_sense == "G":
        return src_sense in ("G", "E") and src_rhs >= tgt_rhs
    if tgt_sense == "E":
        return src_sense == "E" and src_rhs == tgt_rhs
    return False


def verify_vipr_gz_exact(
    vipr_gz: Path,
    lmps: dict,
    expected_gz_sha: str = None,
    expected_raw_sha: str = None,
    expected_raw_bytes: int = None,
    expected_derivs: int = None,
) -> dict:
    """Verify every header, constraint, bound, and derivation step of `vipr_gz` in exact rational arithmetic."""
    t0 = time.time()
    if not vipr_gz.is_file():
        fail(f"Missing VIPR file {vipr_gz}")

    gz_sha = sha256_file(vipr_gz)
    if expected_gz_sha is not None and gz_sha != expected_gz_sha:
        fail(f"VIPR gz SHA-256 mismatch on {vipr_gz.name}: {gz_sha} != {expected_gz_sha}")

    raw_h = hashlib.sha256()
    raw_bytes = 0
    with gzip.open(vipr_gz, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            raw_h.update(chunk)
            raw_bytes += len(chunk)
    raw_sha = raw_h.hexdigest()
    if expected_raw_sha is not None and raw_sha != expected_raw_sha:
        fail(f"{vipr_gz.name}: decompressed SHA-256 mismatch: {raw_sha} != {expected_raw_sha}")
    if expected_raw_bytes is not None and raw_bytes != expected_raw_bytes:
        fail(f"{vipr_gz.name}: decompressed byte count mismatch: {raw_bytes} != {expected_raw_bytes}")

    with gzip.open(vipr_gz, "rt", encoding="utf-8") as f:
        def next_nonempty():
            for line in f:
                s = line.strip()
                if s and not s.startswith("%"):
                    return s
            return None

        ver_line = next_nonempty()
        if not ver_line or not ver_line.startswith("VER "):
            fail(f"{vipr_gz.name}: missing VER header")
        ver_str = ver_line.split()[1]
        if ver_str not in ("1.0", "1.1"):
            fail(f"{vipr_gz.name}: unsupported VIPR version {ver_str}")

        var_line = next_nonempty()
        parts = var_line.split()
        if parts[0] != "VAR":
            fail(f"{vipr_gz.name}: expected VAR, got {var_line!r}")
        n_vars = int(parts[1])
        var_names = [next_nonempty() for _ in range(n_vars)]
        stripped_names = [vn[2:] if vn.startswith("t_") else vn for vn in var_names]
        if set(stripped_names) != set(lmps["col_order"]) or len(var_names) != len(lmps["col_order"]):
            fail(f"{vipr_gz.name}: VAR section does not match MPS columns ({len(var_names)} vs {len(lmps['col_order'])})")

        int_line = next_nonempty()
        parts = int_line.split()
        if parts[0] != "INT":
            fail(f"{vipr_gz.name}: expected INT, got {int_line!r}")
        n_ints = int(parts[1])
        int_indices = set()
        while len(int_indices) < n_ints:
            ln = next_nonempty()
            if ln is None:
                fail(f"{vipr_gz.name}: unexpected EOF in INT section")
            for tok in ln.split():
                int_indices.add(int(tok))
        vipr_int_names = {stripped_names[i] for i in int_indices}
        if vipr_int_names != lmps["int_cols"]:
            fail(f"{vipr_gz.name}: INT section does not match MPS integer columns")

        obj_sense_line = next_nonempty()
        if obj_sense_line != "OBJ min":
            fail(f"{vipr_gz.name}: expected 'OBJ min', got {obj_sense_line!r}")
        obj_terms_line = next_nonempty()
        oparts = obj_terms_line.split()
        n_obj = int(oparts[0])
        vipr_obj = {}
        if n_obj > 0:
            if len(oparts) != 1 + 2 * n_obj:
                fail(f"{vipr_gz.name}: malformed OBJ line")
            for k in range(n_obj):
                vi = int(oparts[1 + 2 * k])
                vc = Fraction(oparts[2 + 2 * k])
                if vc != 0:
                    vipr_obj[stripped_names[vi]] = vc
        mps_obj_nz = {c: v for c, v in lmps["obj_coeffs"].items() if v != 0}
        if vipr_obj != mps_obj_nz:
            fail(f"{vipr_gz.name}: OBJ coefficients do not match MPS objective")

        con_line = next_nonempty()
        cparts = con_line.split()
        if cparts[0] != "CON":
            fail(f"{vipr_gz.name}: expected CON, got {con_line!r}")
        m_con = int(cparts[1])
        b_con = int(cparts[2])

        constraints = {}
        mps_rows_multiset = Counter()
        for r in lmps["row_order"]:
            if r == lmps["obj_row"]:
                continue
            rmap = frozenset((c, v) for c, v in lmps["row_coeffs"][r].items() if v != 0)
            mps_rows_multiset[(lmps["row_sense"][r], lmps["rhs"].get(r, Fraction(0)), rmap)] += 1

        vipr_rows_multiset = Counter()
        vipr_var_lb = {}
        vipr_var_ub = {}

        for idx in range(m_con):
            ln = next_nonempty()
            toks = ln.split()
            cname, sense, rhs = toks[0], toks[1], Fraction(toks[2])
            if toks[3] == "OBJ":
                coeffs = {i: vipr_obj[stripped_names[i]] for i in range(n_vars) if stripped_names[i] in vipr_obj}
            else:
                nnz = int(toks[3])
                coeffs = {}
                for k in range(nnz):
                    vi = int(toks[4 + 2 * k])
                    val = Fraction(toks[5 + 2 * k])
                    if val != 0:
                        nv = coeffs.get(vi, Fraction(0)) + val
                        if nv == 0:
                            coeffs.pop(vi, None)
                        else:
                            coeffs[vi] = nv
            constraints[idx] = (sense, rhs, coeffs, frozenset())

            if idx < m_con - b_con:
                named_coeffs = frozenset((stripped_names[vi], val) for vi, val in coeffs.items())
                vipr_rows_multiset[(sense, rhs, named_coeffs)] += 1
            else:
                if len(coeffs) != 1:
                    fail(f"{vipr_gz.name}: bound constraint {cname} has {len(coeffs)} vars")
                vi, val = next(iter(coeffs.items()))
                if val != 1:
                    fail(f"{vipr_gz.name}: bound constraint {cname} has coeff {val} != 1")
                vname = stripped_names[vi]
                if sense == "G":
                    vipr_var_lb[vname] = rhs
                elif sense == "L":
                    vipr_var_ub[vname] = rhs
                elif sense == "E":
                    vipr_var_lb[vname] = rhs
                    vipr_var_ub[vname] = rhs
                else:
                    fail(f"{vipr_gz.name}: unexpected bound sense {sense!r}")

        if vipr_rows_multiset != mps_rows_multiset:
            fail(f"{vipr_gz.name}: VIPR CON rows do not match MPS rows verbatim")
        for c in lmps["col_order"]:
            if vipr_var_lb.get(c) != lmps["lb"][c] or vipr_var_ub.get(c) != lmps["ub"][c]:
                fail(f"{vipr_gz.name}: VIPR bound mismatch on {c}")

        rtp_line = next_nonempty()
        if rtp_line != "RTP infeas":
            fail(f"{vipr_gz.name}: expected 'RTP infeas', got {rtp_line!r}")

        sol_line = next_nonempty()
        if sol_line != "SOL 0":
            fail(f"{vipr_gz.name}: expected 'SOL 0', got {sol_line!r}")

        der_line = next_nonempty()
        dparts = der_line.split()
        if dparts[0] != "DER":
            fail(f"{vipr_gz.name}: expected DER, got {der_line!r}")
        n_der = int(dparts[1])
        if expected_derivs is not None and n_der != expected_derivs:
            fail(f"{vipr_gz.name}: DER count {n_der} != expected {expected_derivs}")

        rule_counts = defaultdict(int)
        last_idx = m_con - 1
        for step in range(n_der):
            idx = m_con + step
            last_idx = idx
            ln = next_nonempty()
            if ln is None:
                fail(f"{vipr_gz.name}: premature EOF at derivation step {step}/{n_der}")
            lbrace = ln.find("{")
            rbrace = ln.rfind("}")
            if lbrace < 0 or rbrace < lbrace:
                fail(f"{vipr_gz.name}: malformed DER line at idx={idx}")
            lhs_toks = ln[:lbrace].split()
            reason_toks = ln[lbrace + 1:rbrace].split()

            cname, sense, rhs = lhs_toks[0], lhs_toks[1], Fraction(lhs_toks[2])
            if lhs_toks[3] == "OBJ":
                coeffs = {i: vipr_obj[stripped_names[i]] for i in range(n_vars) if stripped_names[i] in vipr_obj}
            else:
                nnz = int(lhs_toks[3])
                coeffs = {}
                for k in range(nnz):
                    vi = int(lhs_toks[4 + 2 * k])
                    val = Fraction(lhs_toks[5 + 2 * k])
                    if val != 0:
                        nv = coeffs.get(vi, Fraction(0)) + val
                        if nv == 0:
                            coeffs.pop(vi, None)
                        else:
                            coeffs[vi] = nv

            rtype = reason_toks[0]
            rule_counts[rtype] += 1

            if rtype == "asm":
                constraints[idx] = (sense, rhs, coeffs, frozenset({idx}))

            elif rtype in ("lin", "rnd"):
                k_terms = int(reason_toks[1])
                if len(reason_toks) != 2 + 2 * k_terms:
                    fail(f"{vipr_gz.name}: malformed {rtype} at idx={idx}")
                comb_coeffs = {}
                comb_rhs = Fraction(0)
                comb_asms = set()
                for t in range(k_terms):
                    c_id = int(reason_toks[2 + 2 * t])
                    mult = Fraction(reason_toks[3 + 2 * t])
                    if mult == 0:
                        continue
                    if c_id not in constraints:
                        fail(f"{vipr_gz.name}: idx={idx} references unknown constraint {c_id}")
                    cs, crh, cvec, casms = constraints[c_id]
                    if sense == "L":
                        if (cs == "L" and mult < 0) or (cs == "G" and mult > 0):
                            fail(f"{vipr_gz.name}: invalid multiplier sign at idx={idx} for L target")
                    elif sense == "G":
                        if (cs == "G" and mult < 0) or (cs == "L" and mult > 0):
                            fail(f"{vipr_gz.name}: invalid multiplier sign at idx={idx} for G target")
                    elif sense == "E":
                        if cs != "E":
                            fail(f"{vipr_gz.name}: non-E constraint {c_id} used for E target at idx={idx}")
                    else:
                        fail(f"{vipr_gz.name}: unknown target sense {sense!r} at idx={idx}")

                    comb_rhs += mult * crh
                    for vi, cv in cvec.items():
                        nv = comb_coeffs.get(vi, Fraction(0)) + mult * cv
                        if nv == 0:
                            comb_coeffs.pop(vi, None)
                        else:
                            comb_coeffs[vi] = nv
                    comb_asms.update(casms)

                if rtype == "rnd":
                    for vi, cv in comb_coeffs.items():
                        if vi not in int_indices or cv.denominator != 1:
                            fail(f"{vipr_gz.name}: invalid rnd coeff at idx={idx}")
                    if sense == "L":
                        comb_rhs = Fraction(math.floor(comb_rhs))
                    elif sense == "G":
                        comb_rhs = Fraction(math.ceil(comb_rhs))
                    else:
                        fail(f"{vipr_gz.name}: rnd cannot derive E at idx={idx}")

                if not _dominates(sense, comb_coeffs, comb_rhs, sense, coeffs, rhs):
                    fail(f"{vipr_gz.name}: {rtype} verification FAILED at idx={idx} ({cname})")
                constraints[idx] = (sense, rhs, coeffs, frozenset(comb_asms))

            elif rtype == "uns":
                if len(reason_toks) != 5:
                    fail(f"{vipr_gz.name}: malformed uns at idx={idx}")
                i1, a1, i2, a2 = int(reason_toks[1]), int(reason_toks[2]), int(reason_toks[3]), int(reason_toks[4])
                for cid in (i1, a1, i2, a2):
                    if cid not in constraints:
                        fail(f"{vipr_gz.name}: uns at idx={idx} references unknown id {cid}")
                s1, r1, v1, asm1 = constraints[i1]
                s2, r2, v2, asm2 = constraints[i2]
                if not _dominates(s1, v1, r1, sense, coeffs, rhs):
                    fail(f"{vipr_gz.name}: uns branch 1 ({i1}) does not dominate target idx={idx}")
                if not _dominates(s2, v2, r2, sense, coeffs, rhs):
                    fail(f"{vipr_gz.name}: uns branch 2 ({i2}) does not dominate target idx={idx}")

                as1, ar1, av1, _ = constraints[a1]
                as2, ar2, av2, _ = constraints[a2]
                u1, d1 = _normalize_to_le(as1, av1, ar1)
                u2, d2 = _normalize_to_le(as2, av2, ar2)
                if {k: -v for k, v in u1.items()} != u2:
                    fail(f"{vipr_gz.name}: uns split vectors not opposite at idx={idx}")
                for vi, cv in u1.items():
                    if vi not in int_indices or cv.denominator != 1:
                        fail(f"{vipr_gz.name}: uns split non-integer var {vi}={cv} at idx={idx}")
                if math.floor(d1) + math.floor(d2) < -1:
                    fail(f"{vipr_gz.name}: uns split has integer gap at idx={idx}")

                new_asms = (asm1 - {a1}) | (asm2 - {a2})
                constraints[idx] = (sense, rhs, coeffs, new_asms)

            else:
                fail(f"{vipr_gz.name}: unsupported derivation rule {rtype!r} at idx={idx}")

        fs, frh, fvec, fasms = constraints[last_idx]
        if fasms:
            fail(f"{vipr_gz.name}: final derivation {last_idx} still has undischarged assumptions")
        if not _is_absurdity(fs, fvec, frh):
            fail(f"{vipr_gz.name}: final derivation {last_idx} is NOT an unconditional contradiction")

    return {
        "file": vipr_gz.name,
        "gz_sha256": gz_sha,
        "raw_sha256": raw_sha,
        "raw_bytes": raw_bytes,
        "ver": ver_str,
        "vars_matched_mps": n_vars,
        "ints_matched_mps": n_ints,
        "obj_matched_mps": True,
        "con_rows_matched_mps": sum(vipr_rows_multiset.values()),
        "con_bounds_matched_mps": b_con,
        "rtp": "infeas",
        "derivations_verified": n_der,
        "rule_counts": dict(rule_counts),
        "final_contradiction": f"0 {fs} {frh} (asms=empty)",
        "pure_python_vipr_verdict": "PURE_PYTHON_EXACT_VERIFIED",
        "elapsed_s": round(time.time() - t0, 3),
    }


def main():
    ap = argparse.ArgumentParser(description="Pure-Python Exact-Rational VIPR 1.0/1.1 Infeasibility Verifier")
    ap.add_argument("--vipr", required=True, help="Path to gzipped complete VIPR file (.vipr.gz)")
    ap.add_argument("--mps", required=True, help="Path to corresponding unpresolved leaf .mps.gz")
    ap.add_argument("--expected-derivs", type=int, default=None, help="Optional expected derivation count")
    args = ap.parse_args()

    lmps = parse_mps_exact(Path(args.mps))
    res = verify_vipr_gz_exact(Path(args.vipr), lmps, expected_derivs=args.expected_derivs)
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
