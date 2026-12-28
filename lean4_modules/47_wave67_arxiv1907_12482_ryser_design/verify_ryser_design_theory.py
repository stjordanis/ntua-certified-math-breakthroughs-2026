#!/usr/bin/env python3
"""
Standalone, cross-platform, zero-float (`fractions.Fraction`), `python3 -O`-safe (zero `assert`
statements) verifier for Wave-67 Module #272 (`RyserDesignTheory.lean`, Ryser-Woodall Design Theory,
Two-Replication Theorem, Bridges-Kramer Near-Uniformity, and `lambda = 1` Resolution,
`arXiv:1907.12482`).

Checks performed by default (no external dependencies beyond Python 3.9+ stdlib):
  1. Self-AST check confirming zero Python `assert` statements (`python3 -O` safe).
  2. Strict raw + comment-stripped 14-token forbidden-token scan and Unix LF check.
  3. Exact source SHA-256 verification and public theorem inventory check (`18` public theorems).
  4. Independent pure-Python exact rational (`Fraction`, zero floating-point) verification of:
     - Symmetric-design complementation dichotomy (`k = 2*lam` Hadamard invariance on `(7, 4, 2)`
       Fano-complement vs. `k != 2*lam` Type-1 Ryser construction on `(7, 3, 1)` Fano plane and
       `(11, 5, 2)` Paley biplane) and involutivity of `complementAt`.
     - Sharp order threshold `v >= 4` (exhaustive non-existence of Ryser designs for `0 <= v <= 3`).
     - Woodall's global harmonic invariant `rho`, affine degree-harmonic law
       `lam*(v - 1)*s(p) = rho*(r(p) - 1)`, point quadratic `lam*s(p)^2 - rho*s(p) + rho = 0`,
       off-diagonal pair identity `rho * sum_{p,q in B} (|B| - lam)^(-1) = lam*s(p)*s(q)`,
       two-replication theorem `r_1 + r_2 = v + 1`, and cross-class unit harmonic sum across
       `FanoRyser(7, 2)`, `BiplaneRyser(11, 3)`, and `NearPencil(v, 1)` for `4 <= v <= 12`.

Optional kernel replay flag:
  --run-lean       Invoke Lean 4.33.1 with strict flags
                   (`-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true
                    -D warningAsError=true -D maxHeartbeats=400000`) and verify `#print axioms`
                   on all `18 / 18` public theorems strictly inside
                   `{propext, Classical.choice, Quot.sound}`.
"""
from __future__ import annotations

import argparse
import ast
from fractions import Fraction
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
LEAN_FILE = HERE / "RyserDesignTheory.lean"
EXPECTED_SHA256 = "c92abd08db6420af599be780955cf164e231619f61ac6cc0e851a6c3e8c9b423"
NAMESPACE = "Arxiv.«1907.12482».Track11"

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


def is_symmetric_design(v: int, k: int, lam: int, blocks: list[frozenset[int]]) -> bool:
    if not (0 < lam < k and len(set(blocks)) == v and len(blocks) == v):
        return False
    if any(len(b) != k for b in blocks):
        return False
    for i in range(v):
        for j in range(i + 1, v):
            if len(blocks[i] & blocks[j]) != lam:
                return False
    return True


def is_ryser_design(v: int, lam: int, blocks: list[frozenset[int]]) -> bool:
    if not (0 < lam and len(set(blocks)) == v and len(blocks) == v):
        return False
    sizes = [len(b) for b in blocks]
    if any(sz <= lam for sz in sizes) or len(set(sizes)) < 2:
        return False
    for i in range(v):
        for j in range(i + 1, v):
            if len(blocks[i] & blocks[j]) != lam:
                return False
    return True


def complement_at(blocks: list[frozenset[int]], base: frozenset[int]) -> list[frozenset[int]]:
    return [base if b == base else (base ^ b) for b in blocks]


def verify_exact_ryser_woodall_math() -> tuple[bool, dict]:
    # 1. Exhaustive check that no Ryser design exists for 0 <= v <= 3
    for v in range(0, 4):
        all_blocks = [
            frozenset(s)
            for r in range(v + 1)
            for s in itertools.combinations(range(v), r)
        ]
        for fam in itertools.combinations(all_blocks, v):
            fam_list = list(fam)
            for lam in range(1, v + 1):
                if is_ryser_design(v, lam, fam_list):
                    return False, {"error": f"Unexpected Ryser design at v={v}, lam={lam}"}

    # 2. Complementation dichotomy on Fano (7, 3, 1) [k != 2*lam] and Fano-complement (7, 4, 2) [k = 2*lam]
    fano_lines = [
        frozenset({0, 1, 3}),
        frozenset({1, 2, 4}),
        frozenset({2, 3, 5}),
        frozenset({3, 4, 6}),
        frozenset({4, 5, 0}),
        frozenset({5, 6, 1}),
        frozenset({6, 0, 2}),
    ]
    u7 = frozenset(range(7))
    fano_hadamard = [u7 - b for b in fano_lines]
    if not is_symmetric_design(7, 4, 2, fano_hadamard):
        return False, {"error": "Fano complement not symmetric (7,4,2)"}
    had_comp = complement_at(fano_hadamard, fano_hadamard[0])
    if not is_symmetric_design(7, 4, 2, had_comp):
        return False, {"error": "Hadamard k=2*lam complementAt failed symmetric invariance"}
    if any(is_ryser_design(7, lam_try, had_comp) for lam_try in range(1, 7)):
        return False, {"error": "Hadamard k=2*lam complementAt unexpectedly Ryser"}

    fano_ryser = complement_at(fano_lines, fano_lines[0])
    qr11 = {1, 3, 4, 5, 9}
    biplane_11 = [frozenset((x + s) % 11 for x in qr11) for s in range(11)]
    if not is_symmetric_design(11, 5, 2, biplane_11):
        return False, {"error": "Paley biplane not symmetric (11,5,2)"}
    biplane_ryser = complement_at(biplane_11, biplane_11[0])

    designs: list[tuple[str, int, int, list[frozenset[int]]]] = [
        ("FanoRyser(7,2)", 7, 2, fano_ryser),
        ("BiplaneRyser(11,3)", 11, 3, biplane_ryser),
    ]
    for v in range(4, 13):
        np_blocks = [frozenset(range(1, v))] + [frozenset({0, i}) for i in range(1, v)]
        designs.append((f"NearPencil({v},1)", v, 1, np_blocks))

    checked = []
    for name, v, lam, blocks in designs:
        if not is_ryser_design(v, lam, blocks):
            return False, {"error": f"{name} failed IsRyserDesign"}
        if any(len(b) >= v for b in blocks):
            return False, {"error": f"{name} failed |B| < v"}
        base = blocks[0]
        if set(complement_at(complement_at(blocks, base), base)) != set(blocks):
            return False, {"error": f"{name} failed complementAt_involutive"}

        gaps = [Fraction(len(b) - lam, 1) for b in blocks]
        rho = Fraction(1, 1) + Fraction(lam, 1) * sum(
            (Fraction(1, 1) / g for g in gaps), Fraction(0, 1)
        )
        degs = [sum(1 for b in blocks if p in b) for p in range(v)]
        s_vec = [
            sum(
                (Fraction(1, 1) / gaps[idx] for idx, b in enumerate(blocks) if p in b),
                Fraction(0, 1),
            )
            for p in range(v)
        ]
        for p in range(v):
            if Fraction(lam * (v - 1), 1) * s_vec[p] != rho * Fraction(degs[p] - 1, 1):
                return False, {"error": f"{name} affine Woodall identity failed at p={p}"}
            if Fraction(lam, 1) * s_vec[p] * s_vec[p] - rho * s_vec[p] + rho != Fraction(0, 1):
                return False, {"error": f"{name} quadratic Woodall identity failed at p={p}"}
        deg_set = sorted(set(degs))
        if len(deg_set) != 2 or deg_set[0] < 2 or deg_set[1] >= v or deg_set[0] + deg_set[1] != v + 1:
            return False, {"error": f"{name} two-replication theorem failed: {deg_set}"}
        for p in range(v):
            for q in range(p + 1, v):
                joint = sum(
                    (
                        Fraction(1, 1) / gaps[idx]
                        for idx, b in enumerate(blocks)
                        if (p in b and q in b)
                    ),
                    Fraction(0, 1),
                )
                if rho * joint != Fraction(lam, 1) * s_vec[p] * s_vec[q]:
                    return False, {"error": f"{name} distinct-points identity failed at ({p},{q})"}
                if degs[p] != degs[q] and joint != Fraction(1, 1):
                    return False, {"error": f"{name} cross-class unit sum failed at ({p},{q})"}
        checked.append(
            {
                "design": name,
                "v": v,
                "lam": lam,
                "replications": deg_set,
                "woodall_rho": f"{rho.numerator}/{rho.denominator}",
            }
        )

    return True, {
        "threshold_v_le_3_exhaustively_empty": True,
        "hadamard_7_4_2_dichotomy_verified": True,
        "ryser_designs_verified": checked,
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
        olean = Path(td) / "RyserDesignTheory.olean"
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
        lines = ["import RyserDesignTheory"] + [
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
    ap = argparse.ArgumentParser(description="Standalone -O-safe verifier for Module #272 (arXiv:1907.12482).")
    ap.add_argument("--run-lean", action="store_true", help="Also invoke Lean 4.33.1 and `#print axioms` on all 18 theorems.")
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
    if len(pub_thms) != 18:
        print(f"FAIL: Expected 18 public theorems, found {len(pub_thms)}", flush=True)
        return 1

    math_ok, math_res = verify_exact_ryser_woodall_math()
    if not math_ok:
        print(f"FAIL: Exact rational Ryser-Woodall verification failed: {json.dumps(math_res)}", flush=True)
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
