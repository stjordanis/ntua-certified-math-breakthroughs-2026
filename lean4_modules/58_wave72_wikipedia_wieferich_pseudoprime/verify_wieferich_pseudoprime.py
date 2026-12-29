#!/usr/bin/env python3
"""
Standalone, cross-platform, zero-float, `python3 -O`-safe (zero `assert` statements) verifier
for Wave-72Q Module #283 (`WieferichPseudoprimeObstructions.lean`, Composite Wieferich
Pseudoprimes / Ordowski's Conjecture on OEIS A001220,
`FormalConjectures/Wikipedia/WieferichPseudoprime.lean`).

Checks performed by default (no external dependencies beyond Python 3.9+ stdlib):
  1. Self-AST check confirming zero Python `assert` statements (`python3 -O` safe).
  2. Strict raw + comment-stripped 14-token forbidden-token scan and Unix LF check.
  3. Exact source SHA-256 verification and public theorem inventory check (`26` public theorems).
  4. Independent pure-Python exact integer (zero floating-point) verification of:
     - Exact Wieferich primality and non-cubic-Wieferich status of `1093` and `3511`.
     - Exact failure of `1093 * 3511` modulo `1093`.
     - Exhaustive scan of ALL primes `p <= 10,000` confirming `{1093, 3511}` are the ONLY
       Wieferich primes up to `10,000`.
     - Exact threshold checks `3511^2 > 10,930,000` and `1093 * 10001 > 10,930,000`.
     - Spot checks of the three eliminated Cunningham families: Mersenne `2^n - 1` (`n = 2..40`),
       `2^n + 1` (`n = 1..40`), and Wagstaff `(2^n + 1)/3` (`odd n = 3..39`).
     - Exact obstructed residue count `1830 / 2310` (`79.22%`) modulo `2310 = 2 * 3 * 5 * 7 * 11`.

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
LEAN_FILE = HERE / "WieferichPseudoprimeObstructions.lean"
EXPECTED_SHA256 = "c5f0adc8a44756a72950485be22ed784ff0cb19b01183a6be731bb5c9e8715c8"
NAMESPACE = "WieferichPseudoprime.Track16"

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


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def verify_exact_wieferich_math() -> tuple[bool, dict]:
    # 1. Known Wieferich primes 1093 and 3511 (and non-cubic-Wieferich)
    for p in (1093, 3511):
        if not is_prime(p):
            return False, {"error": f"{p} is not prime"}
        if pow(2, p - 1, p * p) != 1:
            return False, {"error": f"{p} failed Wieferich congruence"}
        if pow(2, p - 1, p * p * p) == 1:
            return False, {"error": f"{p} unexpectedly satisfied cubic-Wieferich congruence"}

    # 2. Product 1093 * 3511 fails mod 1093
    if pow(2, 1093 * 3511 - 1, 1093) == 1:
        return False, {"error": "1093 * 3511 unexpectedly passed mod 1093"}

    # 3. Exhaustive scan of ALL primes p <= 10,000
    all_primes = [p for p in range(2, 10001) if is_prime(p)]
    wief_primes = [p for p in all_primes if pow(2, p - 1, p * p) == 1]
    if wief_primes != [1093, 3511]:
        return False, {"error": f"Unexpected Wieferich primes <= 10,000: {wief_primes}"}

    # 4. Exact threshold inequalities for c <= 10,930,000
    if not (3511 * 3511 > 10930000 and 1093 * 10001 > 10930000):
        return False, {"error": "10,930,000 bound check failed"}

    # 5. Infinite Cunningham families spot-check
    for n in range(2, 41):
        c = (1 << n) - 1
        if pow(2, c - 1, c * c) == 1:
            return False, {"error": f"Mersenne n={n} satisfied Wieferich congruence"}
    for n in range(1, 41):
        c = (1 << n) + 1
        if pow(2, c - 1, c * c) == 1:
            return False, {"error": f"2^n + 1 at n={n} satisfied Wieferich congruence"}
    for n in range(3, 40, 2):
        val = (1 << n) + 1
        if val % 3 != 0:
            return False, {"error": f"3 did not divide 2^{n} + 1"}
        c = val // 3
        if pow(2, c - 1, c * c) == 1:
            return False, {"error": f"Wagstaff n={n} satisfied Wieferich congruence"}

    # 6. Exact obstructed residue count modulo 2310 = 2 * 3 * 5 * 7 * 11
    cnt2310 = sum(1 for r in range(2310) if any(r % p == 0 for p in (2, 3, 5, 7, 11)))
    if cnt2310 != 1830:
        return False, {"error": f"Mod-2310 count mismatch: {cnt2310} != 1830"}

    return True, {
        "primes_scanned_le_10000": len(all_primes),
        "wieferich_primes_le_10000": wief_primes,
        "certified_composite_nonexistence_bound": 10930000,
        "cunningham_families_checked": {"mersenne_n": "2..40", "two_pow_add_one_n": "1..40", "wagstaff_odd_n": "3..39"},
        "mod_2310_obstructed_residues": cnt2310,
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
        olean = Path(td) / "WieferichPseudoprimeObstructions.olean"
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
        lines = ["import WieferichPseudoprimeObstructions"] + [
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
    ap = argparse.ArgumentParser(description="Standalone -O-safe verifier for Module #283 (Wieferich Pseudoprimes, Wikipedia/WieferichPseudoprime.lean).")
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

    math_ok, math_res = verify_exact_wieferich_math()
    if not math_ok:
        print(f"FAIL: Exact Wieferich verification failed: {json.dumps(math_res)}", flush=True)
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
        "exact_wieferich_verification": math_res,
        "lean_replayed": args.run_lean,
    }
    print(json.dumps(summary, indent=2), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
