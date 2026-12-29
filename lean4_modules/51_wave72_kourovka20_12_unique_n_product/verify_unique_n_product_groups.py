#!/usr/bin/env python3
"""
Standalone, cross-platform, zero-float, `python3 -O`-safe (zero `assert` statements) verifier
for Wave-72G Module #276 (`UniqueNProductGroups.lean`, Structural Theory, Extension & Product
Closure, Orderability, Strojnowski's Two-Unique-Products Theorem, and Kaplansky Corollaries for
Kourovka Problem 20.12, `Kourovka/20_12.lean`).

Checks performed by default (no external dependencies beyond Python 3.9+ stdlib):
  1. Self-AST check confirming zero Python `assert` statements (`python3 -O` safe).
  2. Strict raw + comment-stripped 14-token forbidden-token scan and Unix LF check.
  3. Exact source SHA-256 verification and public theorem inventory check (`25` public theorems).
  4. Independent pure-Python exact integer/combinatorial (zero floating-point) verification of:
     - Torsion obstruction on finite cyclic groups `Z/mZ` (`m = 2..8`): `A = B = Z/mZ` admits `0`
       unique products.
     - Non-commutativity of the discrete integer Heisenberg group `H_3(Z)` and `90/90` structured &
       deterministic randomized `u.-n-p.` / Strojnowski `t.u.p.` trials for `n in {2, 3, 4}`.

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
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "UniqueNProductGroups.lean"
EXPECTED_SHA256 = "795b407e70ce9e1af4911a0faca16077f49f63cc460e2272e4a1c91e00b5b376"
NAMESPACE = "Kourovka.«20.12».Track13"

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


def heis_mul(x: tuple[int, int, int], y: tuple[int, int, int]) -> tuple[int, int, int]:
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2] + x[0] * y[1])


def unique_product_count(sets: list[list], mul_fn) -> int:
    counts: dict = {}
    for tup in itertools.product(*sets):
        acc = tup[0]
        for x in tup[1:]:
            acc = mul_fn(acc, x)
        counts[acc] = counts.get(acc, 0) + 1
    return sum(1 for v in counts.values() if v == 1)


def verify_exact_kourovka_20_12_math() -> tuple[bool, dict]:
    for m in range(2, 9):
        elems = list(range(m))
        u = unique_product_count([elems, elems], lambda a, b, mod=m: (a + b) % mod)
        if u != 0:
            return False, {"error": f"Z/{m}Z unexpectedly had {u} unique products"}

    x0 = (1, 0, 0)
    y0 = (0, 1, 0)
    if heis_mul(x0, y0) == heis_mul(y0, x0):
        return False, {"error": "HeisenbergInt failed non-commutativity check"}

    rng = random.Random(20261229)
    heis_pool = [(a, b, c) for a in range(-2, 3) for b in range(-2, 3) for c in range(-2, 3)]
    trials = 0
    for n_fold in (2, 3, 4):
        for _ in range(30):
            sets = [rng.sample(heis_pool, rng.randint(2, 4)) for _ in range(n_fold)]
            uc = unique_product_count(sets, heis_mul)
            if uc < 2:
                return False, {"error": f"HeisenbergInt n={n_fold} failed t.u.p.: uc={uc}"}
            trials += 1

    return True, {
        "finite_cyclic_torsion_obstruction_m_2_to_8": True,
        "heisenberg_int_nonabelian": True,
        "heisenberg_int_tup_and_unp_trials_passed": trials,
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
        olean = Path(td) / "UniqueNProductGroups.olean"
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
        lines = ["import UniqueNProductGroups"] + [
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
    ap = argparse.ArgumentParser(description="Standalone -O-safe verifier for Module #276 (Kourovka 20.12).")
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

    math_ok, math_res = verify_exact_kourovka_20_12_math()
    if not math_ok:
        print(f"FAIL: Exact group verification failed: {json.dumps(math_res)}", flush=True)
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
        "exact_group_verification": math_res,
        "lean_replayed": args.run_lean,
    }
    print(json.dumps(summary, indent=2), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
