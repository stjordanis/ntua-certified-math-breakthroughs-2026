#!/usr/bin/env python3
"""
Standalone, cross-platform, zero-float (`fractions.Fraction`), `python3 -O`-safe (zero `assert`
statements) verifier for Wave-66 Module #271 (`TriangularPackingBounds.lean`, Newman-Oler-Melissen-
Graham-Lubachevsky Triangular Disk Packing Bounds, `arXiv:math/0406252`).

Checks performed by default (no external dependencies beyond Python 3.9+ stdlib):
  1. Self-AST check confirming zero Python `assert` statements (`python3 -O` safe).
  2. Strict raw + comment-stripped 13-token forbidden-token scan and Unix LF check.
  3. Exact source SHA-256 verification and public theorem inventory check (`10` public theorems).
  4. Independent pure-Python exact rational (`Fraction`, zero floating-point) verification of:
     - Barycentric `m^2`-subtriangle floor partition `InCell` and diameter scaling `<= s / m`
       across dense rational barycentric simplex grids for `m in {1, 2, 3, 4}`.
     - Exact polynomial sum-of-squares (SOS) identities underlying the zero-trigonometry 6-point
       planar disk-kissing theorem (`cone_vertical` and `cone_neg_horiz`).
     - Exact barycentric corner truncation (`alpha, beta, gamma >= 2/3`) and central hexagon
       centroid distance bound (`dist(x, O)^2 <= (s / 3)^2` for `0 <= alpha, beta, gamma <= 2/3`)
       certifying the `k = 4` (`9`-disk `=> 3 <= s`) resolution.
     - Exact Eisenstein quadratic form `4*(di^2 + di*dj + dj^2) = (2*di + dj)^2 + 3*dj^2 >= 4`
       and convex-hull weights `w_a + w_b + w_c = 1` for the `T_k`-point hexagonal lattice rack
       across `2 <= k <= 12`.

Optional kernel replay flag:
  --run-lean       Invoke `lake env lean` with strict flags
                   (`-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true
                    -D warningAsError=true -D maxHeartbeats=400000`) and verify `#print axioms`
                   on all `10 / 10` public theorems strictly inside
                   `{propext, Classical.choice, Quot.sound}`.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import math
import re
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "TriangularPackingBounds.lean"
EXPECTED_SHA256 = "794745227ef4e2f5385055eae8b6c4fde6d8d52b1fec1791144d3b984d880199"
NAMESPACE = "Arxiv.«math.0406252».Track10"

FORBIDDEN_TOKENS = [
    "sorry", "admit", "native_decide", "Lean.ofReduceBool", "Lean.trustCompiler",
    "set_option", "axiom", "unsafe", "implemented_by", "extern", "partial", "opaque", "sorryAx",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check_zero_asserts() -> bool:
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    return not any(isinstance(node, ast.Assert) for node in ast.walk(tree))


def strip_lean_comments(src: str) -> str:
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth == 0 and src[i:i + 2] == "--":
            nl = src.find("\n", i)
            if nl == -1:
                break
            out.append("\n")
            i = nl + 1
        elif src[i:i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            i += 1
    return "".join(out)


def scan_hygiene(raw_bytes: bytes) -> dict:
    crlf_count = raw_bytes.count(b"\r\n")
    cr_count = raw_bytes.count(b"\r")
    text = raw_bytes.decode("utf-8")
    stripped = strip_lean_comments(text)
    raw_hits = {}
    stripped_hits = {}
    for tok in FORBIDDEN_TOKENS:
        rh = text.count(tok)
        sh = stripped.count(tok)
        if rh:
            raw_hits[tok] = rh
        if sh:
            stripped_hits[tok] = sh
    return {
        "crlf_count": crlf_count,
        "cr_count": cr_count,
        "raw_forbidden_hits": raw_hits,
        "stripped_forbidden_hits": stripped_hits,
        "clean": (crlf_count == 0 and cr_count == 0 and not raw_hits and not stripped_hits),
    }


def equilateral_dist_sq(da: Fraction, db: Fraction, dc: Fraction) -> Fraction:
    # For unit-side equilateral triangle {a, b, c} and da + db + dc = 0:
    # ||da*a + db*b + dc*c||^2 = -(da*db + db*dc + dc*da)
    return -(da * db + db * dc + dc * da)


def assign_cell(m: int, a: Fraction, b: Fraction, g: Fraction) -> tuple[int, int]:
    i = math.floor(m * a)
    j = math.floor(m * b)
    l = math.floor(m * g)
    if i + j + l == m:
        if l >= 1:
            return (i, j)
        if i >= 1:
            return (i - 1, j)
        return (i, j - 1)
    if i + j + l + 1 == m:
        return (i, j)
    return (m - 1 - i, m - 1 - j)


def in_cell(m: int, cell: tuple[int, int], a: Fraction, b: Fraction, g: Fraction) -> bool:
    c1, c2 = cell
    if c1 + c2 < m:
        return (c1 <= m * a) and (c2 <= m * b) and (m - 1 - c1 - c2 <= m * g)
    return (m * a <= m - c1) and (m * b <= m - c2) and (m * g <= c1 + c2 - m + 1)


def verify_exact_rational_geometry() -> tuple[bool, dict]:
    # 1. Verify InCell covering and cell diameter <= 1/m on rational simplex grid
    denom = 12
    simplex_pts = []
    for u in range(denom + 1):
        for v in range(denom + 1 - u):
            w = denom - u - v
            simplex_pts.append((Fraction(u, denom), Fraction(v, denom), Fraction(w, denom)))

    cells_ok = True
    for m in (1, 2, 3, 4):
        buckets: dict[tuple[int, int], list[tuple[Fraction, Fraction, Fraction]]] = {}
        for pt in simplex_pts:
            c = assign_cell(m, *pt)
            if not (0 <= c[0] < m and 0 <= c[1] < m and in_cell(m, c, *pt)):
                cells_ok = False
            buckets.setdefault(c, []).append(pt)
        if len(buckets) > m * m:
            cells_ok = False
        inv_m_sq = Fraction(1, m * m)
        for pts in buckets.values():
            for p1 in pts:
                for p2 in pts:
                    if equilateral_dist_sq(p1[0] - p2[0], p1[1] - p2[1], p1[2] - p2[2]) > inv_m_sq:
                        cells_ok = False

    # 2. Verify exact algebraic SOS cone identities over rational test vectors
    sos_ok = True
    vals = [Fraction(k, 3) for k in range(-6, 7)]
    for x1 in vals:
        for y1 in vals:
            for x2 in vals:
                for y2 in vals:
                    lhs = 3 * (x1 * x2 + y1 * y2) ** 2 - (x1 * y2 - y1 * x2) ** 2
                    rhs_vert = (
                        (y1 ** 2 - 3 * x1 ** 2) * y2 ** 2
                        + (y2 ** 2 - 3 * x2 ** 2) * y1 ** 2
                        + (y1 * y2 + 3 * (x1 * x2)) * (7 * (y1 * y2) + 3 * (x1 * x2))
                    ) / Fraction(3, 1)
                    rhs_horiz = (
                        (3 * x1 ** 2 - y1 ** 2) * (3 * x2 ** 2 - y2 ** 2)
                        + 8 * (y1 ** 2 * y2 ** 2)
                        + 24 * (x1 * x2) * (y1 * y2)
                    ) / Fraction(3, 1)
                    if lhs != rhs_vert or lhs != rhs_horiz:
                        sos_ok = False

    # 3. Verify k=4 central hexagon centroid enclosure dist(x, O)^2 <= (1/3)^2 = 1/9
    two_thirds = Fraction(2, 3)
    one_third = Fraction(1, 3)
    centroid_ok = True
    for a, b, g in simplex_pts:
        if a <= two_thirds and b <= two_thirds and g <= two_thirds:
            if equilateral_dist_sq(a - one_third, b - one_third, g - one_third) > Fraction(1, 9):
                centroid_ok = False

    # 4. Verify hexagonal lattice rack for 2 <= k <= 12
    hex_ok = True
    for k in range(2, 13):
        coords = [(i, j) for i in range(k) for j in range(k) if i + j < k]
        if len(coords) != k * (k + 1) // 2:
            hex_ok = False
        m = k - 1
        for idx1, (i1, j1) in enumerate(coords):
            wa = Fraction(m - (i1 + j1), m)
            wb = Fraction(i1, m)
            wc = Fraction(j1, m)
            if wa < 0 or wb < 0 or wc < 0 or (wa + wb + wc) != 1:
                hex_ok = False
            for idx2 in range(idx1 + 1, len(coords)):
                i2, j2 = coords[idx2]
                di = i1 - i2
                dj = j1 - j2
                if (2 * di + dj) ** 2 + 3 * (dj ** 2) < 4:
                    hex_ok = False

    ok = cells_ok and sos_ok and centroid_ok and hex_ok
    return ok, {
        "barycentric_m2_subtriangles_ok": cells_ok,
        "exact_sos_60deg_cone_identities_ok": sos_ok,
        "k4_central_hexagon_centroid_ball_ok": centroid_ok,
        "hexagonal_rack_sharpness_k2_to_12_ok": hex_ok,
    }


def run_lean_verification(pub_thms: list[str]) -> bool:
    cmd_base = ["lake", "env", "lean"]
    with tempfile.TemporaryDirectory() as td:
        olean = Path(td) / "TriangularPackingBounds.olean"
        cp = subprocess.run(
            [
                *cmd_base,
                f"--root={HERE}",
                "-D", "autoImplicit=false",
                "-D", "relaxedAutoImplicit=false",
                "-D", "pp.unicode.fun=true",
                "-D", "warningAsError=true",
                "-D", "maxHeartbeats=400000",
                "-o", str(olean),
                str(LEAN_FILE),
            ],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        out = ((cp.stdout or "") + "\n" + (cp.stderr or "")).strip()
        if cp.returncode != 0 or out:
            print(f"FAIL: Lean build rc={cp.returncode} output={out[:2000]}", flush=True)
            return False
        ax_file = Path(td) / "check_axioms.lean"
        lines = ["import TriangularPackingBounds"] + [
            f"#print axioms {NAMESPACE}.{t}" for t in pub_thms
        ]
        ax_file.write_bytes(("\n".join(lines) + "\n").encode("utf-8"))
        cp_ax = subprocess.run(
            [*cmd_base, f"--root={td}", str(ax_file)],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        ax_out = (cp_ax.stdout or "") + "\n" + (cp_ax.stderr or "")
        if cp_ax.returncode != 0:
            print(f"FAIL: Axiom check rc={cp_ax.returncode}\n{ax_out[:2000]}", flush=True)
            return False
        for t in pub_thms:
            full = f"{NAMESPACE}.{t}"
            m = re.search(rf"'{re.escape(full)}' depends on axioms:\s*\[([^\]]*)\]", ax_out, re.S)
            if not m:
                print(f"FAIL: Missing #print axioms entry for {full}", flush=True)
                return False
            axs = [a.strip() for a in m.group(1).split(",") if a.strip()]
            bad = [a for a in axs if a not in ALLOWED_AXIOMS]
            if bad:
                print(f"FAIL: Disallowed axioms for {full}: {bad}", flush=True)
                return False
    return True


def main() -> int:
    ap = argparse.ArgumentParser(description="Standalone -O-safe verifier for Module #271 (arXiv:math/0406252).")
    ap.add_argument("--run-lean", action="store_true", help="Also invoke `lake env lean` and `#print axioms` on all 10 theorems.")
    args = ap.parse_args()

    if not check_zero_asserts():
        print("FAIL: Python assert statement detected!", flush=True)
        return 1
    if not LEAN_FILE.is_file():
        print(f"FAIL: Missing {LEAN_FILE}", flush=True)
        return 1

    raw = LEAN_FILE.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    hygiene = scan_hygiene(raw)
    if sha != EXPECTED_SHA256:
        print(f"FAIL: SHA-256 mismatch: got {sha}, expected {EXPECTED_SHA256}", flush=True)
        return 1
    if not hygiene["clean"]:
        print(f"FAIL: Hygiene violation: {json.dumps(hygiene)}", flush=True)
        return 1

    stripped = strip_lean_comments(raw.decode("utf-8"))
    pub_thms = re.findall(r"^(?:theorem|lemma)\s+([A-Za-z0-9_.']+)", stripped, re.M)
    if len(pub_thms) != 10:
        print(f"FAIL: Expected 10 public theorems, found {len(pub_thms)}", flush=True)
        return 1

    math_ok, math_res = verify_exact_rational_geometry()
    if not math_ok:
        print(f"FAIL: Exact rational geometry verification failed: {json.dumps(math_res)}", flush=True)
        return 1

    if args.run_lean:
        if not run_lean_verification(pub_thms):
            return 1

    summary = {
        "status": "PASS",
        "zero_python_asserts": True,
        "source_sha256": sha,
        "public_theorems": len(pub_thms),
        "hygiene": hygiene,
        "exact_rational_verification": math_res,
        "lean_replayed": args.run_lean,
    }
    print(json.dumps(summary, indent=2), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
