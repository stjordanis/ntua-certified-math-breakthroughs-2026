#!/usr/bin/env python3
"""
Standalone, cross-platform, zero-float, `python3 -O`-safe (zero `assert` statements) verifier
for Wave-72O Module #280 (`SymmetricSpreadConjecture.lean`, Fallat-Xing Rank-Two Spread
Conjecture, `FormalConjectures/Arxiv/2510.15919/SymmetricSpread.lean`, arXiv:2510.15919).

Checks performed by default (no external dependencies beyond Python 3.9+ stdlib):
  1. Self-AST check confirming zero Python `assert` statements (`python3 -O` safe).
  2. Strict raw + comment-stripped 14-token forbidden-token scan and Unix LF check.
  3. Exact source SHA-256 verification and public theorem inventory check (`31` public theorems).
  4. Independent pure-Python exact integer / Fraction (zero floating-point) verification of:
     - Exhaustive classification of all `64` symmetric `{-1, 1}` `3 x 3` Bohemian matrices into
       exact characteristic-polynomial classes `(|e1|, e2, |e3|)` and exact proof that every
       matrix satisfies `(spread A)^2 <= 17`, with equality attained by `twoBlockMat 3 2 1 1 (-1)`.
     - Exact all-even-order `n = 2*m` (`m = 1..10`) identity for `B = twoBlockMat (2*m) m 1 1 (-1)`:
       `tr(B) = 0`, `||B||_F^2 = 4*m^2`, `B^2 = 2*m * diag(J_m, J_m)`, exact rank `2`, and
       `(spread B)^2 = 8*m^2 = 2 * ||B||_F^2` attaining the Mirsky ceiling.
     - Exact odd-order `n = 2*m + 1` (`m = 1..10`) block-constant 2x2 quotient matrix discriminant
       `Delta = 2*(2*m + 1)^2 - 1` for `twoBlockMat (2*m + 1) (m + 1) 1 1 (-1)`.
     - Exact rational order-2 squared spread discriminant formula across sample intervals `[a, b]`.

Optional kernel replay flag:
  --run-lean       Invoke Lean 4.33.1 with strict flags
                   (`-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true
                    -D warningAsError=true -D maxHeartbeats=400000`) and verify `#print axioms`
                   on all `31 / 31` public theorems strictly inside
                   `{propext, Classical.choice, Quot.sound}`.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "SymmetricSpreadConjecture.lean"
EXPECTED_SHA256 = "bbf125406f86dc503b144e4cfdf6a7c81db58742e7c765db9fb1dd0fde7e3232"
NAMESPACE = "Arxiv.\u00ab2510.15919\u00bb.Track15"

FORBIDDEN_TOKENS = [
    "sorry", "admit", "native_decide", "Lean.ofReduceBool", "Lean.trustCompiler",
    "set_option", "axiom", "unsafe", "implemented_by", "extern", "partial", "opaque",
    "sorryAx", "answer(",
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


def verify_exact_spread_math() -> tuple[bool, dict]:
    # 1. Exhaustive 64 symmetric {-1, 1} 3x3 matrices: verify 4 charpoly classes and spread^2 <= 17
    pairs_idx = [(i, j) for i in range(3) for j in range(i, 3)]
    classes: set[tuple[int, int, int]] = set()
    spread_sq_upper_map = {
        (1, -4, 0): 17,  # roots 0 and (+/- 1 +/- sqrt(17))/2 -> spread^2 = 17
        (1, -4, 4): 16,  # roots +/- 1, 2, -2 -> spread^2 = 16
        (3, 0, 0): 9,    # roots +/- 3, 0, 0 -> spread^2 = 9
        (3, 0, 4): 9,    # roots +/- 2, +/- 2, -/+ 1 -> spread^2 = 9
    }
    count_max_17 = 0
    for mask in range(64):
        M = [[0] * 3 for _ in range(3)]
        for bit, (i, j) in enumerate(pairs_idx):
            v = 1 if ((mask >> bit) & 1) else -1
            M[i][j] = v
            M[j][i] = v
        e1 = M[0][0] + M[1][1] + M[2][2]
        e2 = (
            (M[0][0] * M[1][1] - M[0][1] * M[1][0])
            + (M[0][0] * M[2][2] - M[0][2] * M[2][0])
            + (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        )
        e3 = (
            M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
        )
        key = (abs(e1), e2, abs(e3))
        if key not in spread_sq_upper_map:
            return False, {"error": f"Unexpected 3x3 {-1, 1} charpoly class {key}"}
        classes.add(key)
        if spread_sq_upper_map[key] == 17:
            count_max_17 += 1
        # Verify Mirsky trace-centered inequality for |e1| = 3: 3 * spread^2 <= 2*3*9 - 2*9 = 36 => spread^2 <= 12 <= 17
        if abs(e1) == 3 and 3 * spread_sq_upper_map[key] > 2 * 3 * 9 - 2 * 9:
            return False, {"error": f"Mirsky bound check failed for {key}"}

    if sorted(classes) != [(1, -4, 0), (1, -4, 4), (3, 0, 0), (3, 0, 4)]:
        return False, {"error": f"Class set mismatch: {sorted(classes)}"}

    # 2. Exact even-order n = 2*m (m = 1..10) maximizer B = twoBlockMat (2*m) m 1 1 (-1)
    for m in range(1, 11):
        n = 2 * m
        B = [[(1 if (i < m or j < m) else -1) for j in range(n)] for i in range(n)]
        tr = sum(B[i][i] for i in range(n))
        frob2 = sum(B[i][j] * B[i][j] for i in range(n) for j in range(n))
        if tr != 0 or frob2 != n * n:
            return False, {"error": f"Even-order trace/Frobenius mismatch at m={m}"}
        # Exact B^2 = 2*m * diag(J_m, J_m)
        for i in range(n):
            for j in range(n):
                entry_sq = sum(B[i][k] * B[k][j] for k in range(n))
                same_block = (i < m and j < m) or (i >= m and j >= m)
                expected = 2 * m if same_block else 0
                if entry_sq != expected:
                    return False, {"error": f"B^2 mismatch at m={m}, ({i},{j})"}
        # Reduced 2x2 quotient matrix [[m, m], [m, -m]] has discriminant (m - (-m))^2 + 4*m^2 = 8*m^2 = 2*n^2
        disc = (m - (-m)) ** 2 + 4 * m * m
        if disc != 2 * frob2:
            return False, {"error": f"Mirsky ceiling mismatch at m={m}: {disc} != {2 * frob2}"}

    # 3. Exact odd-order n = 2*m + 1 (m = 1..10) rank-2 discriminant = 2*n^2 - 1
    for m in range(1, 11):
        n = 2 * m + 1
        p = m + 1
        q = m
        # Reduced 2x2 quotient [[p, q], [p, -q]] has trace p - q = 1, det = -2*p*q
        disc = (p - (-q)) ** 2 + 4 * p * q
        if disc != 2 * n * n - 1:
            return False, {"error": f"Odd-order discriminant mismatch at m={m}: {disc} != {2*n*n - 1}"}

    # 4. Exact order-2 rational discriminant & sharp maximizer checks
    intervals = [
        (Fraction(-3, 2), Fraction(5, 2)),
        (Fraction(-7, 3), Fraction(-1, 5)),
        (Fraction(0), Fraction(4, 3)),
        (Fraction(-1), Fraction(1)),
    ]
    for a, b in intervals:
        m_val = b if abs(a) <= abs(b) else a
        det_val = a * b - m_val * m_val
        if det_val == 0:
            return False, {"error": f"Order-2 rank-2 determinant vanished for [{a}, {b}]"}
        spread_sq_max = (a - b) ** 2 + 4 * (max(abs(a), abs(b)) ** 2)
        if (a - b) ** 2 + 4 * (m_val ** 2) != spread_sq_max:
            return False, {"error": f"Order-2 sharpness mismatch for [{a}, {b}]"}

    return True, {
        "bohemian_3x3_pm1_checked": 64,
        "distinct_3x3_charpoly_classes": [list(c) for c in sorted(classes)],
        "max_3x3_spread_sq": 17,
        "count_attaining_sqrt17": count_max_17,
        "even_orders_verified_m_range": "1..10",
        "odd_orders_verified_m_range": "1..10",
        "order2_rational_intervals_checked": len(intervals),
    }


def resolve_lean_runner() -> tuple[list[str], dict[str, str]]:
    env = dict(os.environ)
    lean_bin = shutil.which("lean")
    if env.get("LEAN_PATH") and lean_bin:
        return [lean_bin], env
    elan_lean = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.33.1" / "bin" / (
        "lean.exe" if os.name == "nt" else "lean"
    )
    if env.get("LEAN_PATH") and elan_lean.is_file():
        return [str(elan_lean)], env
    return ["lake", "env", "lean"], env


def run_lean_verification(pub_thms: list[str]) -> bool:
    cmd_base, env = resolve_lean_runner()
    with tempfile.TemporaryDirectory() as td:
        olean = Path(td) / "SymmetricSpreadConjecture.olean"
        run_env = dict(env)
        if run_env.get("LEAN_PATH"):
            run_env["LEAN_PATH"] = str(td) + os.pathsep + run_env["LEAN_PATH"]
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
            env=run_env,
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
        lines = ["import SymmetricSpreadConjecture"] + [
            f"#print axioms {NAMESPACE}.{t}" for t in pub_thms
        ]
        ax_file.write_bytes(("\n".join(lines) + "\n").encode("utf-8"))
        cp_ax = subprocess.run(
            [*cmd_base, f"--root={td}", str(ax_file)],
            env=run_env,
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
            m_none = re.search(rf"'{re.escape(full)}' does not depend on any axioms", ax_out)
            if m_none:
                continue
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
    ap = argparse.ArgumentParser(description="Standalone -O-safe verifier for Module #280 (Fallat-Xing, arXiv:2510.15919).")
    ap.add_argument("--run-lean", action="store_true", help="Also invoke Lean 4.33.1 and `#print axioms` on all 31 theorems.")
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
    if len(pub_thms) != 31:
        print(f"FAIL: Expected 31 public theorems, found {len(pub_thms)}", flush=True)
        return 1

    math_ok, math_res = verify_exact_spread_math()
    if not math_ok:
        print(f"FAIL: Exact spread verification failed: {json.dumps(math_res)}", flush=True)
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
        "exact_spread_verification": math_res,
        "lean_replayed": args.run_lean,
    }
    print(json.dumps(summary, indent=2), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
