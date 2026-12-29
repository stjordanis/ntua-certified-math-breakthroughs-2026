#!/usr/bin/env python3
"""
Standalone, cross-platform, zero-float, `python3 -O`-safe (zero `assert` statements) verifier
for Wave-72K Module #279 (`TriangularFactorialsObstructions.lean`, Quadratic-Reciprocity Wilson
Obstructions, Prime-Power Splitting, and Pure-Kernel Resolution Through `100!`,
`FormalConjectures/OEIS/142.lean`, OEIS A000142).

Checks performed by default (no external dependencies beyond Python 3.9+ stdlib):
  1. Self-AST check confirming zero Python `assert` statements (`python3 -O` safe).
  2. Strict raw + comment-stripped 14-token forbidden-token scan and Unix LF check.
  3. Exact source SHA-256 verification and public theorem inventory check (`15` public theorems).
  4. Independent pure-Python exact integer (zero floating-point) verification of:
     - Exact `math.isqrt(8 * n! + 1)` across `0 <= n <= 100`, confirming the sole triangular
       factorial indices in `[0, 100]` are `{0, 1, 3, 5}`.
     - All four Wilson-Quadratic-Reciprocity infinite prime-shifted families (`p - 1`, `p - 3`,
       `p - 5`, `p - 6`) across every prime `p < 1000`.
     - All `97` prime quadratic-nonresidue witnesses `p <= 109` embedded in `qnrWitnessTable100`.

Optional kernel replay flag:
  --run-lean       Invoke Lean 4.33.1 with strict flags
                   (`-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true
                    -D warningAsError=true -D maxHeartbeats=400000`) and verify `#print axioms`
                   on all `15 / 15` public theorems strictly inside
                   `{propext, Classical.choice, Quot.sound}`.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import math
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "TriangularFactorialsObstructions.lean"
EXPECTED_SHA256 = "05eb4f86d95e0c99cdfff042eb3ff30392c5efab59d66173a9ba369c1a0fc432"
NAMESPACE = "OeisA142.Track14"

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


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def verify_exact_triangular_factorial_math() -> tuple[bool, dict]:
    sols = []
    for n in range(101):
        val = 8 * math.factorial(n) + 1
        r = math.isqrt(val)
        if r * r == val:
            sols.append(n)
    if sols != [0, 1, 3, 5]:
        return False, {"error": f"Unexpected triangular factorial indices in 0..100: {sols}"}

    primes = [p for p in range(2, 1000) if is_prime(p)]
    fam_counts = {"p-1": 0, "p-3": 0, "p-5": 0, "p-6": 0}
    for p in primes:
        if p % 7 in (3, 5, 6):
            v = (8 * math.factorial(p - 1) + 1) % p
            if v == 0 or pow(v, p // 2, p) != p - 1:
                return False, {"error": f"Family p-1 failed at p={p}"}
            fam_counts["p-1"] += 1
        if p >= 5 and p % 3 == 2:
            v = (8 * math.factorial(p - 3) + 1) % p
            if v == 0 or pow(v, p // 2, p) != p - 1:
                return False, {"error": f"Family p-3 failed at p={p}"}
            fam_counts["p-3"] += 1
        if p >= 7 and p % 24 in (7, 11, 13, 17):
            v = (8 * math.factorial(p - 5) + 1) % p
            if v == 0 or pow(v, p // 2, p) != p - 1:
                return False, {"error": f"Family p-5 failed at p={p}"}
            fam_counts["p-5"] += 1
        if p >= 7 and p % 60 in (13, 19, 23, 29, 31, 37, 41, 47):
            v = (8 * math.factorial(p - 6) + 1) % p
            if v == 0 or pow(v, p // 2, p) != p - 1:
                return False, {"error": f"Family p-6 failed at p={p}"}
            fam_counts["p-6"] += 1

    table = [
        (2, 3), (4, 5), (6, 11), (7, 11), (8, 11), (9, 13), (10, 17), (11, 19), (12, 13), (13, 19),
        (14, 17), (15, 19), (16, 17), (17, 23), (18, 19), (19, 23), (20, 23), (21, 29), (22, 31),
        (23, 29), (24, 31), (25, 29), (26, 29), (27, 31), (28, 37), (29, 37), (30, 31), (31, 37),
        (32, 37), (33, 41), (34, 41), (35, 41), (36, 41), (37, 47), (38, 41), (39, 61), (40, 41),
        (41, 47), (42, 53), (43, 53), (44, 47), (45, 53), (46, 47), (47, 59), (48, 59), (49, 53),
        (50, 53), (51, 59), (52, 71), (53, 61), (54, 59), (55, 71), (56, 59), (57, 61), (58, 59),
        (59, 89), (60, 61), (61, 73), (62, 73), (63, 73), (64, 79), (65, 73), (66, 73), (67, 71),
        (68, 71), (69, 73), (70, 79), (71, 103), (72, 73), (73, 79), (74, 79), (75, 83), (76, 83),
        (77, 83), (78, 83), (79, 103), (80, 83), (81, 89), (82, 83), (83, 89), (84, 89), (85, 97),
        (86, 89), (87, 101), (88, 89), (89, 101), (90, 97), (91, 97), (92, 103), (93, 97), (94, 107),
        (95, 101), (96, 97), (97, 109), (98, 101), (99, 103), (100, 101),
    ]
    if len(table) != 97:
        return False, {"error": f"Expected 97 witness entries, got {len(table)}"}
    seen = set()
    for n, p in table:
        if not is_prime(p) or p > 109:
            return False, {"error": f"Invalid witness prime {p} for n={n}"}
        v = (8 * math.factorial(n) + 1) % p
        if v == 0 or pow(v, p // 2, p) != p - 1:
            return False, {"error": f"QNR witness failed for ({n}, {p})"}
        seen.add(n)
    if seen != (set(range(101)) - {0, 1, 3, 5}):
        return False, {"error": "Witness table coverage mismatch for 0..100"}

    return True, {
        "exact_solutions_0_to_100": sols,
        "qnr_witness_count": len(table),
        "max_witness_prime": max(p for _, p in table),
        "wilson_qr_family_checks_lt_1000": fam_counts,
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
        olean = Path(td) / "TriangularFactorialsObstructions.olean"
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
        lines = ["import TriangularFactorialsObstructions"] + [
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
    ap = argparse.ArgumentParser(description="Standalone -O-safe verifier for Module #279 (OEIS A000142).")
    ap.add_argument("--run-lean", action="store_true", help="Also invoke Lean 4.33.1 and `#print axioms` on all 15 theorems.")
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
    if len(pub_thms) != 15:
        print(f"FAIL: Expected 15 public theorems, found {len(pub_thms)}", flush=True)
        return 1

    math_ok, math_res = verify_exact_triangular_factorial_math()
    if not math_ok:
        print(f"FAIL: Exact triangular-factorial verification failed: {json.dumps(math_res)}", flush=True)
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
        "exact_triangular_factorial_verification": math_res,
        "lean_replayed": args.run_lean,
    }
    print(json.dumps(summary, indent=2), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
