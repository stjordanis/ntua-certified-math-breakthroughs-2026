#!/usr/bin/env python3
"""
Standalone, cross-platform, zero-float, `python3 -O`-safe (zero `assert` statements) verifier
for Wave-68 Module #274 (`ConjugacyExpansiveGroups.lean`, Structural Theory, Element-Cardinality
Expansion, Simple-Group Regimes, and Infinite Odd-Dihedral Counterexamples for Kourovka Problem
19.12, `Kourovka/19_12.lean`).

Checks performed by default (no external dependencies beyond Python 3.9+ stdlib):
  1. Self-AST check confirming zero Python `assert` statements (`python3 -O` safe).
  2. Strict raw + comment-stripped 14-token forbidden-token scan and Unix LF check.
  3. Exact source SHA-256 verification and public theorem inventory check (`19` public theorems).
  4. Independent pure-Python exact integer/combinatorial (zero floating-point) verification of:
     - Universal element-cardinality expansion `|N| <= |N * C|` across all normal subsets `N` and
       conjugacy classes `C` of every tested finite group.
     - Complete conjugacy-expansiveness for cyclic prime-order simple groups `Z/pZ` (`p in {2,3,5,7}`)
       and non-abelian finite simple group `A_5` (`|A_5| = 60`, `5` conjugacy classes, all `160`
       `(N, C)` pairs).
     - Normal-coset collapse (`containedClassCount(N) >= 2` while `N * C <= C`) disproving
       conjugacy-expansiveness for `S_3` (`order 6`) and odd dihedral groups
       `DihedralGroup(2*k + 1)` (`1 <= k <= 6`, orders `6..26`).

Optional kernel replay flag:
  --run-lean       Invoke Lean 4.33.1 with strict flags
                   (`-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true
                    -D warningAsError=true -D maxHeartbeats=400000`) and verify `#print axioms`
                   on all `19 / 19` public theorems strictly inside
                   `{propext, Classical.choice, Quot.sound}`.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import itertools
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "ConjugacyExpansiveGroups.lean"
EXPECTED_SHA256 = "89211d83d9b5ede64db37a615a47c0b4f6d60405cdec6b299b32fa807fc29513"
NAMESPACE = "Kourovka.«19.12».Track12"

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


def perm_compose(p: tuple[int, ...], q: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(p[q[i]] for i in range(len(p)))


def perm_inv(p: tuple[int, ...]) -> tuple[int, ...]:
    out = [0] * len(p)
    for i, v in enumerate(p):
        out[v] = i
    return tuple(out)


def perm_even(p: tuple[int, ...]) -> bool:
    inv = 0
    n = len(p)
    for i in range(n):
        for j in range(i + 1, n):
            if p[i] > p[j]:
                inv += 1
    return (inv % 2) == 0


def check_group_expansiveness(elems: list, mul_fn, inv_fn) -> tuple[bool, int, tuple[int, int] | None]:
    idx_of = {g: i for i, g in enumerate(elems)}
    m = len(elems)
    mul_tbl = [[idx_of[mul_fn(elems[i], elems[j])] for j in range(m)] for i in range(m)]
    inv_tbl = [idx_of[inv_fn(elems[i])] for i in range(m)]

    seen = [False] * m
    classes: list[frozenset[int]] = []
    for x in range(m):
        if not seen[x]:
            cl = set()
            for g in range(m):
                cl.add(mul_tbl[mul_tbl[g][x]][inv_tbl[g]])
            for c in cl:
                seen[c] = True
            classes.append(frozenset(cl))

    k = len(classes)
    class_prod = [[0] * k for _ in range(k)]
    for i in range(k):
        for j in range(k):
            prod_elems = {mul_tbl[a][b] for a in classes[i] for b in classes[j]}
            mask = 0
            for t, cl in enumerate(classes):
                if cl.issubset(prod_elems):
                    mask |= 1 << t
            if sum(len(classes[t]) for t in range(k) if (mask >> t) & 1) != len(prod_elems):
                return False, -1, None
            class_prod[i][j] = mask

    first_violation: tuple[int, int] | None = None
    for n_mask in range(1 << k):
        n_cnt = n_mask.bit_count()
        n_card = sum(len(classes[i]) for i in range(k) if (n_mask >> i) & 1)
        for j in range(k):
            prod_mask = 0
            for i in range(k):
                if (n_mask >> i) & 1:
                    prod_mask |= class_prod[i][j]
            prod_card = sum(len(classes[t]) for t in range(k) if (prod_mask >> t) & 1)
            if prod_card < n_card:
                return False, -2, None
            if prod_mask.bit_count() < n_cnt and first_violation is None:
                first_violation = (n_cnt, prod_mask.bit_count())

    return (first_violation is None), k, first_violation


def verify_exact_kourovka_19_12_math() -> tuple[bool, dict]:
    cyclic_checked = []
    for p in (2, 3, 5, 7):
        ok, k, viol = check_group_expansiveness(
            list(range(p)),
            lambda a, b, mod=p: (a + b) % mod,
            lambda a, mod=p: (-a) % mod,
        )
        if not ok or k != p or viol is not None:
            return False, {"error": f"Z/{p}Z failed conjugacy-expansiveness"}
        cyclic_checked.append(p)

    a5 = [p for p in itertools.permutations(range(5)) if perm_even(p)]
    ok_a5, k_a5, viol_a5 = check_group_expansiveness(a5, perm_compose, perm_inv)
    if not ok_a5 or k_a5 != 5 or viol_a5 is not None:
        return False, {"error": f"A_5 failed conjugacy-expansiveness: ok={ok_a5}, k={k_a5}"}

    s3 = list(itertools.permutations(range(3)))
    ok_s3, k_s3, viol_s3 = check_group_expansiveness(s3, perm_compose, perm_inv)
    if ok_s3 or k_s3 != 3 or viol_s3 is None:
        return False, {"error": "S_3 expected non-expansive"}

    odd_dihedral = []
    for k_idx in range(1, 7):
        m = 2 * k_idx + 1
        elems = [(0, i) for i in range(m)] + [(1, i) for i in range(m)]

        def d_mul(x: tuple[int, int], y: tuple[int, int], mod: int = m) -> tuple[int, int]:
            t1, i = x
            t2, j = y
            if t1 == 0 and t2 == 0:
                return (0, (i + j) % mod)
            if t1 == 0 and t2 == 1:
                return (1, (j - i) % mod)
            if t1 == 1 and t2 == 0:
                return (1, (i + j) % mod)
            return (0, (j - i) % mod)

        def d_inv(x: tuple[int, int], mod: int = m) -> tuple[int, int]:
            t, i = x
            return (0, (-i) % mod) if t == 0 else (1, i)

        ok_d, k_d, viol_d = check_group_expansiveness(elems, d_mul, d_inv)
        if ok_d or k_d != k_idx + 2 or viol_d is None:
            return False, {"error": f"DihedralGroup({m}) expected non-expansive"}
        odd_dihedral.append({"m": m, "order": 2 * m, "classes": k_d, "collapse": list(viol_d)})

    return True, {
        "cyclic_prime_simple_groups_verified": cyclic_checked,
        "a5_order_60_classes_5_pairs_160_expansive": True,
        "s3_order_6_non_expansive": list(viol_s3),
        "odd_dihedral_non_expansive_family": odd_dihedral,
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
        olean = Path(td) / "ConjugacyExpansiveGroups.olean"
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
        lines = ["import ConjugacyExpansiveGroups"] + [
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
    ap = argparse.ArgumentParser(description="Standalone -O-safe verifier for Module #274 (Kourovka 19.12).")
    ap.add_argument("--run-lean", action="store_true", help="Also invoke Lean 4.33.1 and `#print axioms` on all 19 theorems.")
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
    if len(pub_thms) != 19:
        print(f"FAIL: Expected 19 public theorems, found {len(pub_thms)}", flush=True)
        return 1

    math_ok, math_res = verify_exact_kourovka_19_12_math()
    if not math_ok:
        print(f"FAIL: Exact finite-group verification failed: {json.dumps(math_res)}", flush=True)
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
