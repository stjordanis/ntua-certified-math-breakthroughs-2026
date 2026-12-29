#!/usr/bin/env python3
"""
Standalone, cross-platform, zero-float, `python3 -O`-safe (zero `assert` statements) verifier
for Wave-72O Module #281 (`LihWangPermanentConvexity.lean`, Lih-Wang Permanent Convexity
Conjecture, `FormalConjectures/Paper/LihWang.lean`, Open Problems in Numerical Linear Algebra MI-17).

Checks performed by default (no external dependencies beyond Python 3.9+ stdlib):
  1. Self-AST check confirming zero Python `assert` statements (`python3 -O` safe).
  2. Strict raw + comment-stripped 14-token forbidden-token scan and Unix LF check.
  3. Exact source SHA-256 verification and public theorem inventory check (`25` public theorems).
  4. Independent pure-Python exact integer / Fraction (zero floating-point) verification of:
     - Exact flat-matrix permanent `per(J_n) = n! / n^n` for `n = 1..6`.
     - Exact closed-form Bernstein polynomial `per(t*J_n + (1 - t)*I_n)` for `n = 3, 4, 5` and
       exact nonnegativity of Bernstein second differences `a_j - 2*a_{j+1} + a_{j+2} >= 0`
       for `n = 2..12`.
     - Exact closed-form `3 x 3` Birkhoff decomposition, order-3 master algebraic identity,
       and exact Schur-Cauchy-Schwarz SOS identity
       `18*per(A) - 3 - ||A||_F^2 = 12*Schur(lam) + 12*Schur(mu) + 2*r*CS(lam) + 2*s*CS(mu) >= 0`
       across rational doubly stochastic matrices, plus van der Waerden `per(A) >= 2/9`.
     - Exact `t = 1/2` threshold sharpness on `sharpWitnessThree = (1/2)*(I + P_cycle)`:
       exact gap `t*(1 - t)*(2*t - 1)/36`, strictly negative on `(0, 1/2)` and nonnegative on `[1/2, 1]`.

Optional kernel replay flag:
  --run-lean       Invoke Lean 4.33.1 with strict flags
                   (`-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true
                    -D warningAsError=true -D maxHeartbeats=400000`) and verify `#print axioms`
                   on all `25 / 25` public theorems strictly inside
                   `{propext, Classical.choice, Quot.sound}`.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import itertools
import json
import math
import os
import re
import shutil
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "LihWangPermanentConvexity.lean"
EXPECTED_SHA256 = "e657d03cc4badf1393505eab95bb2c3d5f278d3d9e01494f38e6e792b8d0159f"
NAMESPACE = "LihWang.Track15"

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


def perm_exact(M: list[list[Fraction]]) -> Fraction:
    n = len(M)
    tot = Fraction(0)
    for p in itertools.permutations(range(n)):
        prod = Fraction(1)
        for i in range(n):
            prod *= M[p[i]][i]
        tot += prod
    return tot


def schur_cubic(x: Fraction, y: Fraction, z: Fraction) -> Fraction:
    return x * (x - y) * (x - z) + y * (y - x) * (y - z) + z * (z - x) * (z - y)


def verify_exact_lihwang_math() -> tuple[bool, dict]:
    # 1. per(J_n) = n! / n^n for n = 1..6
    for n in range(1, 7):
        Jn = [[Fraction(1, n)] * n for _ in range(n)]
        if perm_exact(Jn) != Fraction(math.factorial(n), n ** n):
            return False, {"error": f"per(J_{n}) mismatch"}

    # 2. Closed-form Bernstein expansion for n = 3, 4, 5 and Bernstein second-difference convexity n = 2..12
    for n in (3, 4, 5):
        Jn = [[Fraction(1, n)] * n for _ in range(n)]
        In = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
        for t in (Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1)):
            M = [[t * Jn[i][j] + (1 - t) * In[i][j] for j in range(n)] for i in range(n)]
            closed = sum(
                Fraction(math.comb(n, j) * math.factorial(n - j), n ** (n - j))
                * ((1 - t) ** j)
                * (t ** (n - j))
                for j in range(n + 1)
            )
            if perm_exact(M) != closed:
                return False, {"error": f"Bernstein formula mismatch n={n} t={t}"}
    for n in range(2, 13):
        a = [Fraction(math.factorial(n - k), n ** (n - k)) for k in range(n + 1)]
        for j in range(n - 1):
            if a[j] - 2 * a[j + 1] + a[j + 2] < 0:
                return False, {"error": f"Bernstein second diff negative at n={n}, j={j}"}

    # 3. Order-3 Birkhoff decomposition, master identity, Schur-CS SOS, and Van der Waerden
    E = [
        [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
        [[0, 1, 0], [0, 0, 1], [1, 0, 0]],
        [[0, 0, 1], [1, 0, 0], [0, 1, 0]],
    ]
    O = [
        [[1, 0, 0], [0, 0, 1], [0, 1, 0]],
        [[0, 1, 0], [1, 0, 0], [0, 0, 1]],
        [[0, 0, 1], [0, 1, 0], [1, 0, 0]],
    ]

    def build_A(lam: tuple[Fraction, ...], mu: tuple[Fraction, ...]) -> list[list[Fraction]]:
        return [
            [sum(lam[k] * E[k][i][j] for k in range(3)) + sum(mu[k] * O[k][i][j] for k in range(3)) for j in range(3)]
            for i in range(3)
        ]

    J3 = [[Fraction(1, 3)] * 3 for _ in range(3)]
    perJ3 = Fraction(2, 9)
    samples = [
        ((Fraction(1), Fraction(0), Fraction(0)), (Fraction(0), Fraction(0), Fraction(0))),
        ((Fraction(1, 2), Fraction(1, 2), Fraction(0)), (Fraction(0), Fraction(0), Fraction(0))),
        ((Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)), (Fraction(0), Fraction(0), Fraction(0))),
        ((Fraction(1, 6), Fraction(1, 6), Fraction(1, 6)), (Fraction(1, 6), Fraction(1, 6), Fraction(1, 6))),
        ((Fraction(1, 2), Fraction(0), Fraction(0)), (Fraction(1, 2), Fraction(0), Fraction(0))),
        ((Fraction(1, 4), Fraction(1, 4), Fraction(0)), (Fraction(1, 2), Fraction(0), Fraction(0))),
        ((Fraction(2, 5), Fraction(1, 5), Fraction(0)), (Fraction(1, 5), Fraction(1, 5), Fraction(0))),
        ((Fraction(3, 7), Fraction(1, 7), Fraction(1, 7)), (Fraction(1, 7), Fraction(1, 7), Fraction(0))),
        ((Fraction(1, 5), Fraction(0), Fraction(0)), (Fraction(2, 5), Fraction(2, 5), Fraction(0))),
    ]
    for lam, mu in samples:
        A = build_A(lam, mu)
        # Verify closed-form Birkhoff decomposition from Lean proof
        t_min = min(A[0][0], A[1][1], A[2][2])
        dl = (t_min, t_min + A[0][1] - A[2][2], t_min + A[0][2] - A[1][1])
        dm = (A[0][0] - t_min, A[2][2] - t_min, A[1][1] - t_min)
        if any(x < 0 for x in dl + dm) or sum(dl) + sum(dm) != 1:
            return False, {"error": "Closed-form Birkhoff weights invalid"}
        if build_A(dl, dm) != A:
            return False, {"error": "Closed-form Birkhoff reconstruction mismatch"}
        p = perm_exact(A)
        frob2 = sum(A[i][j] ** 2 for i in range(3) for j in range(3))
        s = sum(dl)
        r = sum(dm)
        cs_u = (dl[0] - dl[1]) ** 2 + (dl[1] - dl[2]) ** 2 + (dl[2] - dl[0]) ** 2
        cs_v = (dm[0] - dm[1]) ** 2 + (dm[1] - dm[2]) ** 2 + (dm[2] - dm[0]) ** 2
        sos_rhs = 12 * schur_cubic(*dl) + 12 * schur_cubic(*dm) + 2 * r * cs_u + 2 * s * cs_v
        if 18 * p - 3 - frob2 != sos_rhs or sos_rhs < 0 or p < perJ3:
            return False, {"error": "Order-3 Schur-CS SOS or van der Waerden check failed"}
        for t in (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(4, 5)):
            M = [[t * J3[i][j] + (1 - t) * A[i][j] for j in range(3)] for i in range(3)]
            diff = (t * perJ3 + (1 - t) * p) - perm_exact(M)
            master = t * (1 - t) * ((2 - t) * p + (2 - 4 * t) / 9 - (3 + frob2) * (1 - t) / 6)
            if diff != master:
                return False, {"error": f"Order-3 master identity mismatch at t={t}"}
            if t >= Fraction(1, 2) and diff < 0:
                return False, {"error": f"Order-3 Lih-Wang failed at t={t}"}

    # 4. Exact sharpness witness at t = 1/2
    A_sharp = [
        [Fraction(1, 2), Fraction(1, 2), Fraction(0)],
        [Fraction(0), Fraction(1, 2), Fraction(1, 2)],
        [Fraction(1, 2), Fraction(0), Fraction(1, 2)],
    ]
    p_sharp = perm_exact(A_sharp)
    if p_sharp != Fraction(1, 4):
        return False, {"error": f"sharpWitnessThree permanent mismatch: {p_sharp}"}
    for t in (Fraction(1, 6), Fraction(1, 4), Fraction(1, 3), Fraction(49, 100), Fraction(1, 2), Fraction(2, 3), Fraction(5, 6)):
        M = [[t * J3[i][j] + (1 - t) * A_sharp[i][j] for j in range(3)] for i in range(3)]
        diff = (t * perJ3 + (1 - t) * p_sharp) - perm_exact(M)
        expected = t * (1 - t) * (2 * t - 1) / 36
        if diff != expected:
            return False, {"error": f"Sharpness identity mismatch at t={t}"}
        if Fraction(0) < t < Fraction(1, 2) and diff >= 0:
            return False, {"error": f"Expected strict failure at t={t}"}

    return True, {
        "J_n_verified_range": "1..6",
        "bernstein_closed_form_verified_n": [3, 4, 5],
        "bernstein_sec_diff_verified_n": "2..12",
        "birkhoff_schur_sos_samples_checked": len(samples),
        "sharp_witness_t_points_checked": 7,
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
        olean = Path(td) / "LihWangPermanentConvexity.olean"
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
        lines = ["import LihWangPermanentConvexity"] + [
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
    ap = argparse.ArgumentParser(description="Standalone -O-safe verifier for Module #281 (Lih-Wang, OPNLA MI-17).")
    ap.add_argument("--run-lean", action="store_true", help="Also invoke Lean 4.33.1 and `#print axioms` on all 25 theorems.")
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
    if len(pub_thms) != 25:
        print(f"FAIL: Expected 25 public theorems, found {len(pub_thms)}", flush=True)
        return 1

    math_ok, math_res = verify_exact_lihwang_math()
    if not math_ok:
        print(f"FAIL: Exact Lih-Wang verification failed: {json.dumps(math_res)}", flush=True)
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
        "exact_lihwang_verification": math_res,
        "lean_replayed": args.run_lean,
    }
    print(json.dumps(summary, indent=2), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
