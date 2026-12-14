#!/usr/bin/env python3
"""Independent hostile clean-room audit for genus-sym-g62-2 (raw MPS + primal + corner linking)."""
from collections import defaultdict
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path
import re
import sys

REPO = Path(__file__).resolve().parents[3]
BASE = REPO / "outputs" / "wave13_20261213" / "miplib_open_closer"
MPS = BASE / "instances" / "genus-sym-g62-2.mps.gz"
SOL = BASE / "certificates" / "genus-sym-g62-2_sol5_38.sol.gz"
CERT = BASE / "certificates" / "genus-sym-g62-2_cert_bundle.json"
CERT_GZ = BASE / "certificates" / "genus-sym-g62-2_cert_bundle.json.gz"
VERIFIER = BASE / "scripts" / "verify_genus_certificate.py"


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_raw_mps_strict(mps_path: Path):
    raw_gz = mps_path.read_bytes()
    gz_sha = hashlib.sha256(raw_gz).hexdigest()
    decomp = gzip.decompress(raw_gz)
    decomp_sha = hashlib.sha256(decomp).hexdigest()

    sec = None
    in_int = False
    n_rows = []
    rhs_names = set()
    bnd_names = set()
    bound_types = defaultdict(int)
    sections_seen = []

    rs = {}
    rt = defaultdict(dict)
    rhs = {}
    obj = {}
    ints = set()
    lb, ub = {}, {}
    cols = []
    seen = set()

    for raw in decomp.decode("utf-8").splitlines():
        line = raw.rstrip("\r\n")
        if not line.strip() or line[0] == "*":
            continue
        if not line[0].isspace():
            sec = line.split()[0]
            sections_seen.append(sec)
            if sec == "ENDATA":
                break
            if sec not in {"NAME", "ROWS", "COLUMNS", "RHS", "BOUNDS"}:
                raise RuntimeError(f"Unexpected MPS section: {sec}")
            continue
        t = line.split()
        if sec == "ROWS":
            sense, name = t[0], t[1]
            if sense not in ("N", "E", "L", "G") or name in rs:
                raise RuntimeError(f"Bad row: {t}")
            rs[name] = sense
            if sense == "N":
                n_rows.append(name)
        elif sec == "COLUMNS":
            if len(t) >= 3 and t[1] == "'MARKER'":
                m = t[2].strip("'")
                if m == "INTORG":
                    in_int = True
                elif m == "INTEND":
                    in_int = False
                else:
                    raise RuntimeError(f"Unknown marker: {t}")
                continue
            c = t[0]
            if c not in seen:
                seen.add(c)
                cols.append(c)
            if in_int:
                ints.add(c)
            for i in range(1, len(t), 2):
                r, v = t[i], Fraction(t[i + 1])
                if rs[r] == "N":
                    if r != n_rows[0]:
                        raise RuntimeError(f"Multiple N rows used: {r}")
                    obj[c] = obj.get(c, Fraction(0)) + v
                else:
                    rt[r][c] = rt[r].get(c, Fraction(0)) + v
        elif sec == "RHS":
            rhs_names.add(t[0])
            for i in range(1, len(t), 2):
                r = t[i]
                if r in rhs:
                    raise RuntimeError(f"Duplicate RHS for row {r}")
                rhs[r] = Fraction(t[i + 1])
        elif sec == "BOUNDS":
            bt, bn, c = t[0], t[1], t[2]
            bnd_names.add(bn)
            bound_types[bt] += 1
            if bt == "BV":
                ints.add(c)
                lb[c] = Fraction(0)
                ub[c] = Fraction(1)
            elif bt == "UP":
                ub[c] = Fraction(t[3])
            elif bt == "LO":
                lb[c] = Fraction(t[3])
            elif bt == "FX":
                lb[c] = ub[c] = Fraction(t[3])
            elif bt == "UI":
                ints.add(c)
                ub[c] = Fraction(t[3])
            elif bt == "LI":
                ints.add(c)
                lb[c] = Fraction(t[3])
            else:
                raise RuntimeError(f"Unsupported bound type: {t}")

    eff_lb, eff_ub = {}, {}
    for c in cols:
        eff_lb[c] = lb.get(c, Fraction(0))
        eff_ub[c] = ub.get(c, Fraction(1) if c in ints else None)

    return {
        "gz_sha256": gz_sha,
        "gz_bytes": len(raw_gz),
        "decomp_sha256": decomp_sha,
        "decomp_bytes": len(decomp),
        "sections_seen": sections_seen,
        "n_rows": n_rows,
        "rhs_names": sorted(rhs_names),
        "bnd_names": sorted(bnd_names),
        "bound_types": dict(bound_types),
        "rs": rs,
        "rt": rt,
        "rhs": rhs,
        "obj": obj,
        "ints": ints,
        "eff_lb": eff_lb,
        "eff_ub": eff_ub,
        "cols": cols,
    }


def strict_corner_linking_audit(mps):
    rs, rt, rhs, cols = mps["rs"], mps["rt"], mps["rhs"], mps["cols"]
    c_pat = re.compile(r"^c(\d+)_(\d+)_(\d+)$")
    darts_by_f = defaultdict(set)
    for c in cols:
        m = c_pat.match(c)
        if m:
            darts_by_f[int(m.group(1))].add((int(m.group(2)), int(m.group(3))))
    Fmax = len(darts_by_f)
    darts = sorted(darts_by_f[0])
    verts = sorted({u for u, v in darts} | {v for u, v in darts})
    adj = {v: sorted({w for u, w in darts if u == v}) for v in verts}

    # Check exact p-variable uniqueness per deg-3 vertex
    deg3_p_list = defaultdict(list)
    for c in cols:
        if c.startswith("p"):
            toks = [int(x) for x in c[1:].split("_")]
            if len(toks) == 4:
                deg3_p_list[toks[0]].append(c)
    for v in verts:
        if len(adj[v]) == 3 and len(deg3_p_list[v]) != 1:
            raise RuntimeError(f"deg-3 vertex {v} has {len(deg3_p_list[v])} p-vars: {deg3_p_list[v]}")

    # Track deg>=4 linking SEPARATELY by convention A (p_{v,u,w}=1 => c(u,v)==c(v,w)) vs convention B (p_{v,u,w}=1 => c(w,v)==c(v,u))
    # WITHOUT mixing them!
    convA_up = defaultdict(set)  # c(u,v) - c(v,w) + p_{v,u,w} <= 1
    convA_dn = defaultdict(set)  # c(v,w) - c(u,v) + p_{v,u,w} <= 1
    convB_up = defaultdict(set)  # c(w,v) - c(v,u) + p_{v,u,w} <= 1
    convB_dn = defaultdict(set)  # c(v,u) - c(w,v) + p_{v,u,w} <= 1

    # Also inspect face activation exact coefficients
    face_act_coeffs = set()

    for r, terms in rt.items():
        s = rs[r]
        rh = rhs.get(r, Fraction(0))
        keys = list(terms.keys())
        if s == "L" and rh == 0 and len(terms) == len(darts) + 1:
            xs = [k for k in keys if k.startswith("x") and k[1:].isdigit()]
            if len(xs) == 1 and terms[xs[0]] == 1:
                for k in keys:
                    if k != xs[0]:
                        face_act_coeffs.add(str(terms[k]))
        if len(terms) == 3:
            ps = [k for k in keys if k.startswith("p")]
            cs = [k for k in keys if c_pat.match(k)]
            if len(ps) == 1 and len(cs) == 2:
                pk = ps[0]
                ptoks = [int(x) for x in pk[1:].split("_")]
                if len(ptoks) != 3:
                    continue
                m1, m2 = c_pat.match(cs[0]), c_pat.match(cs[1])
                f1, u1, v1 = int(m1.group(1)), int(m1.group(2)), int(m1.group(3))
                f2, u2, v2 = int(m2.group(1)), int(m2.group(2)), int(m2.group(3))
                if f1 != f2:
                    continue
                if s == "G":
                    a1, a2, ap, b = -terms[cs[0]], -terms[cs[1]], -terms[pk], -rh
                elif s == "L":
                    a1, a2, ap, b = terms[cs[0]], terms[cs[1]], terms[pk], rh
                else:
                    continue
                if {a1, a2} != {1, -1} or ap != 1 or b != 1:
                    continue
                pos_c = (u1, v1) if a1 == 1 else (u2, v2)
                neg_c = (u2, v2) if a1 == 1 else (u1, v1)
                vp, up, wp = ptoks
                if pos_c == (up, vp) and neg_c == (vp, wp):
                    convA_up[(vp, up, wp)].add(f1)
                elif pos_c == (vp, wp) and neg_c == (up, vp):
                    convA_dn[(vp, up, wp)].add(f1)
                elif pos_c == (wp, vp) and neg_c == (vp, up):
                    convB_up[(vp, up, wp)].add(f1)
                elif pos_c == (vp, up) and neg_c == (wp, vp):
                    convB_dn[(vp, up, wp)].add(f1)

    conv_per_v = {}
    for v in verts:
        if len(adj[v]) >= 4:
            all_A = all(
                len(convA_up[(v, u, w)]) == Fmax and len(convA_dn[(v, u, w)]) == Fmax
                for u in adj[v] for w in adj[v] if u != w
            )
            all_B = all(
                len(convB_up[(v, u, w)]) == Fmax and len(convB_dn[(v, u, w)]) == Fmax
                for u in adj[v] for w in adj[v] if u != w
            )
            if not (all_A or all_B):
                raise RuntimeError(f"Mixed or incomplete corner convention at deg>=4 vertex {v}: all_A={all_A}, all_B={all_B}")
            conv_per_v[v] = "A" if all_A else "B"

    return {
        "n_verts": len(verts),
        "n_darts": len(darts),
        "Fmax": Fmax,
        "deg_dist": {d: sum(1 for v in verts if len(adj[v]) == d) for d in sorted({len(adj[v]) for v in verts})},
        "deg_ge4_conventions": sorted(set(conv_per_v.values())),
        "deg_ge4_count": len(conv_per_v),
        "face_act_coeffs_exact": sorted(face_act_coeffs),
    }


def verify_primal_exact(mps, sol_path: Path):
    sol_bytes = sol_path.read_bytes()
    sol_sha = hashlib.sha256(sol_bytes).hexdigest()
    vals = {}
    with gzip.open(sol_path, "rt", encoding="utf-8") as f:
        for raw in f:
            s = raw.strip()
            if not s or s.startswith("#") or s.startswith("="):
                continue
            parts = s.split()
            if len(parts) < 2:
                continue
            name, sval = parts[0], parts[1]
            if name in vals:
                raise RuntimeError(f"Duplicate sol var {name}")
            vals[name] = Fraction(sval)

    col_set = set(mps["cols"])
    unknown_cols = sorted(set(vals.keys()) - col_set)
    if unknown_cols:
        raise RuntimeError(f"Unknown cols in sol: {unknown_cols[:5]}")

    int_viols = []
    bnd_viols = []
    for c in mps["cols"]:
        x = vals.get(c, Fraction(0))
        if c in mps["ints"] and x.denominator != 1:
            int_viols.append((c, str(x)))
        lo, hi = mps["eff_lb"][c], mps["eff_ub"][c]
        if lo is not None and x < lo:
            bnd_viols.append((c, "LO", str(x), str(lo)))
        if hi is not None and x > hi:
            bnd_viols.append((c, "UP", str(x), str(hi)))

    exact_obj = sum(mps["obj"][c] * vals.get(c, Fraction(0)) for c in mps["obj"])

    # Check ALL rows in exact Fraction on raw MPS AND with exact -1/3 substitution on face-activation rows
    raw_row_viols = []
    exact_third_row_viols = []
    max_raw_viol = Fraction(0)
    max_third_viol = Fraction(0)
    c_third_trunc = Fraction("-0.333333333333333")
    c_third_exact = Fraction(-1, 3)

    for r, sense in mps["rs"].items():
        if sense == "N":
            continue
        rh = mps["rhs"].get(r, Fraction(0))
        lhs_raw = Fraction(0)
        lhs_exact_third = Fraction(0)
        for c, a in mps["rt"][r].items():
            xv = vals.get(c, Fraction(0))
            if xv != 0:
                lhs_raw += a * xv
                a_ex = c_third_exact if a == c_third_trunc else a
                lhs_exact_third += a_ex * xv

        def calc_viol(lhs_v):
            if sense == "E":
                return abs(lhs_v - rh)
            elif sense == "L":
                return max(Fraction(0), lhs_v - rh)
            elif sense == "G":
                return max(Fraction(0), rh - lhs_v)
            raise RuntimeError(sense)

        v_raw = calc_viol(lhs_raw)
        v_th = calc_viol(lhs_exact_third)
        if v_raw > max_raw_viol:
            max_raw_viol = v_raw
        if v_th > max_third_viol:
            max_third_viol = v_th
        if v_raw > 0:
            raw_row_viols.append({"row": r, "sense": sense, "lhs": str(lhs_raw), "rhs": str(rh), "viol": str(v_raw), "viol_float": float(v_raw)})
        if v_th > 0:
            exact_third_row_viols.append({"row": r, "sense": sense, "lhs": str(lhs_exact_third), "rhs": str(rh), "viol": str(v_th)})

    return {
        "sol_sha256": sol_sha,
        "sol_bytes": len(sol_bytes),
        "exact_obj": str(exact_obj),
        "int_violations": len(int_viols),
        "bound_violations": len(bnd_viols),
        "total_constraint_rows": sum(1 for s in mps["rs"].values() if s != "N"),
        "raw_mps_row_violations_count": len(raw_row_viols),
        "raw_mps_max_violation_exact": str(max_raw_viol),
        "raw_mps_max_violation_float": float(max_raw_viol),
        "raw_mps_violated_rows": raw_row_viols,
        "exact_one_third_row_violations_count": len(exact_third_row_viols),
        "exact_one_third_max_violation": str(max_third_viol),
    }


def main():
    mps = parse_raw_mps_strict(MPS)
    linking = strict_corner_linking_audit(mps)
    primal = verify_primal_exact(mps, SOL)
    out = {
        "mps_meta": {
            "gz_sha256": mps["gz_sha256"],
            "gz_bytes": mps["gz_bytes"],
            "decomp_sha256": mps["decomp_sha256"],
            "decomp_bytes": mps["decomp_bytes"],
            "sections_seen": mps["sections_seen"],
            "n_rows": mps["n_rows"],
            "rhs_names": mps["rhs_names"],
            "bnd_names": mps["bnd_names"],
            "bound_types": mps["bound_types"],
            "n_cols": len(mps["cols"]),
            "n_ints": len(mps["ints"]),
            "n_rows_total": len(mps["rs"]),
        },
        "artifact_hashes": {
            "cert_bundle_json_sha256": sha256_file(CERT),
            "cert_bundle_json_gz_sha256": sha256_file(CERT_GZ),
            "verifier_sha256": sha256_file(VERIFIER),
        },
        "strict_linking_audit": linking,
        "primal_exact_audit": primal,
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
