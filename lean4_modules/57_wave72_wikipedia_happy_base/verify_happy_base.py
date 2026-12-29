#!/usr/bin/env python3
"""
Standalone, cross-platform, zero-float, `python3 -O`-safe (zero `assert` statements) verifier
for Wave-72Q Module #282 (`HappyBaseObstructions.lean`, Happy Bases Conjecture,
`FormalConjectures/Wikipedia/HappyBase.lean`).

Checks performed by default (no external dependencies beyond Python 3.9+ stdlib):
  1. Self-AST check confirming zero Python `assert` statements (`python3 -O` safe).
  2. Strict raw + comment-stripped 14-token forbidden-token scan and Unix LF check.
  3. Exact source SHA-256 verification and public theorem inventory check (`26` public theorems).
  4. Independent pure-Python exact integer (zero floating-point) verification of:
     - Universal contraction bound `sumSqDigits(b, n) < n` for `b = 2..40`, `n in [3*b^2, 3*b^2 + 400)`.
     - Complete happiness of base `2` (`n = 1..500`) and base `4` (`n = 1..200`).
     - Explicit odd-base fixed points `n = k * (2k + 1) + (k + 1)` (`k = 1..250`).
     - Explicit mod-10 polynomial fixed points (`b = 10t + 2`, `b = 10t + 8`).
     - Exact obstructed residue count `1715 / 2210` (`77.60%`) modulo `2210 = 2 * 5 * 13 * 17`.
     - Complete extraction and exact verification of all `181` composite `(b^2 + 1)` divisors
       (`compDivisors500`) and all `67` non-1 periodic-orbit certificates (`primeCycles500`,
       `344` total steps) covering every even base `6 <= b <= 500`.

Optional kernel replay flag:
  --run-lean       Invoke Lean 4.33.1 with strict flags
                   (`-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true
                    -D warningAsError=true -D maxHeartbeats=400000`) and verify `#print axioms`
                   on all `26 / 26` public theorems strictly inside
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
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "HappyBaseObstructions.lean"
EXPECTED_SHA256 = "d3a2b036cc88eb375a6260cec97d1f32b8b704480260c6fbf5b6a0d078f6d391"
NAMESPACE = "HappyBase.Track16"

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
        pat = re.compile(rf"\b{re.escape(tok)}\b") if tok[0].isalnum() and tok[-1].isalnum() else re.compile(re.escape(tok))
        rh = len(pat.findall(text))
        sh = len(pat.findall(stripped))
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


def sum_sq_digits(b: int, n: int) -> int:
    s = 0
    while n > 0:
        n, r = divmod(n, b)
        s += r * r
    return s


def verify_exact_happy_base_math(stripped_lean: str) -> tuple[bool, dict]:
    # 1. Universal contraction bound n >= 3*b^2 for b = 2..40
    for b in range(2, 41):
        for n in range(3 * b * b, 3 * b * b + 400):
            if not (sum_sq_digits(b, n) < n):
                return False, {"error": f"Contraction failed at b={b}, n={n}"}

    # 2. Base 2 (n=1..500) and Base 4 (n=1..200) all reach 1
    for b, lim in ((2, 500), (4, 200)):
        for n in range(1, lim + 1):
            x = n
            for _ in range(50):
                if x == 1:
                    break
                x = sum_sq_digits(b, x)
            if x != 1:
                return False, {"error": f"Base {b} did not reach 1 for n={n}"}

    # 3. Odd bases b = 2*k + 1 (k=1..250): explicit 2-digit fixed point k*b + (k + 1)
    for k in range(1, 251):
        b = 2 * k + 1
        n = k * b + (k + 1)
        if not (n > 1 and sum_sq_digits(b, n) == n):
            return False, {"error": f"Odd fixed point failed for b={b}"}

    # 4. Mod-10 polynomial fixed points
    for t in range(1, 60):
        b = 10 * t + 2
        n = (2 * t) * b + (4 * t + 1)
        if not (n > 1 and sum_sq_digits(b, n) == n):
            return False, {"error": f"Mod 10 == 2 fixed point failed for t={t}"}
    for t in range(0, 60):
        b = 10 * t + 8
        n = (2 * t + 2) * b + (4 * t + 4)
        if not (n > 1 and sum_sq_digits(b, n) == n):
            return False, {"error": f"Mod 10 == 8 fixed point failed for t={t}"}

    # 5. Exact obstructed residue count modulo 2210 = 2 * 5 * 13 * 17
    cnt2210 = sum(
        1 for r in range(2210)
        if (r % 2 == 1) or (r % 5 in (2, 3)) or (r % 13 in (5, 8)) or (r % 17 in (4, 13))
    )
    if cnt2210 != 1715:
        return False, {"error": f"Mod-2210 count mismatch: {cnt2210} != 1715"}

    # 6. Extract & verify compDivisors500 and primeCycles500 directly from Lean source
    m_comp = re.search(r"def compDivisors500\s*:\s*List\s*\([^\)]+\)\s*:=\s*\[(.*?)\]", stripped_lean, re.S)
    m_cyc = re.search(r"def primeCycles500\s*:\s*List\s*\([^\)]+\)\s*:=\s*\[(.*?)\]", stripped_lean, re.S)
    if not m_comp or not m_cyc:
        return False, {"error": "Failed to locate compDivisors500 / primeCycles500 in Lean source"}

    comp_pairs = [(int(a), int(b)) for a, b in re.findall(r"\(\s*(\d+)\s*,\s*(\d+)\s*\)", m_comp.group(1))]
    cyc_triples = [(int(a), int(b), int(c)) for a, b, c in re.findall(r"\(\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*\)", m_cyc.group(1))]
    if len(comp_pairs) != 181:
        return False, {"error": f"Expected 181 compDivisors500 entries, got {len(comp_pairs)}"}
    if len(cyc_triples) != 67:
        return False, {"error": f"Expected 67 primeCycles500 entries, got {len(cyc_triples)}"}

    comp_map = dict(comp_pairs)
    cyc_map = {b: (st, per) for b, st, per in cyc_triples}
    total_cycle_steps = sum(per for _, _, per in cyc_triples)
    if total_cycle_steps != 344:
        return False, {"error": f"Expected 344 total cycle steps, got {total_cycle_steps}"}

    for b in range(6, 501, 2):
        val = b * b + 1
        if b in comp_map:
            d = comp_map[b]
            if not (1 < d < val and val % d == 0):
                return False, {"error": f"Invalid composite divisor d={d} for b={b}"}
        elif b in cyc_map:
            st, per = cyc_map[b]
            if not (st > 1 and per > 0):
                return False, {"error": f"Invalid cycle params for b={b}"}
            cur = st
            for _ in range(per):
                if not (cur != 1 and cur < b ** 4):
                    return False, {"error": f"Cycle hit 1 or overflow at b={b}, cur={cur}"}
                cur = sum_sq_digits(b, cur)
            if cur != st:
                return False, {"error": f"Cycle did not close at b={b}"}
        else:
            return False, {"error": f"Even base b={b} uncovered"}

    return True, {
        "contraction_bases_checked": "2..40",
        "base2_and_base4_checked": {"base2_max_n": 500, "base4_max_n": 200},
        "odd_fixed_points_checked_max_b": 501,
        "mod_2210_obstructed_residues": cnt2210,
        "even_bases_6_to_500_composite_divisors": len(comp_pairs),
        "even_bases_6_to_500_prime_cycles": len(cyc_triples),
        "prime_cycles_total_steps": total_cycle_steps,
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
        olean = Path(td) / "HappyBaseObstructions.olean"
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
        lines = ["import HappyBaseObstructions"] + [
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
    ap = argparse.ArgumentParser(description="Standalone -O-safe verifier for Module #282 (Happy Bases, Wikipedia/HappyBase.lean).")
    ap.add_argument("--run-lean", action="store_true", help="Also invoke Lean 4.33.1 and `#print axioms` on all 26 theorems.")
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
    if len(pub_thms) != 26:
        print(f"FAIL: Expected 26 public theorems, found {len(pub_thms)}", flush=True)
        return 1

    math_ok, math_res = verify_exact_happy_base_math(stripped)
    if not math_ok:
        print(f"FAIL: Exact happy-base verification failed: {json.dumps(math_res)}", flush=True)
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
        "exact_happy_base_verification": math_res,
        "lean_replayed": args.run_lean,
    }
    print(json.dumps(summary, indent=2), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
