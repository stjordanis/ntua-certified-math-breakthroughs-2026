#!/usr/bin/env python3
"""
Standalone, cross-platform, zero-float, `python3 -O`-safe (zero `assert` statements) verifier
for Wave-72K Module #278 (`BellPerfectPowerObstructions.lean`, Modular Periodicity, Universal
2-Adic Ceiling, Infinite-Family Natural-Density Obstructions, and Complete Small-Order
Resolution for Bell Numbers, `FormalConjectures/OEIS/110.lean`, OEIS A000110).

Checks performed by default (no external dependencies beyond Python 3.9+ stdlib):
  1. Self-AST check confirming zero Python `assert` statements (`python3 -O` safe).
  2. Strict raw + comment-stripped 14-token forbidden-token scan and Unix LF check.
  3. Exact source SHA-256 verification and public theorem inventory check (`19` public theorems).
  4. Independent pure-Python exact integer (zero floating-point) verification of:
     - Exact Bell numbers `B_0 .. B_300` via Pascal recurrence.
     - Single-pass binomial-shift diagonal invariants for `bellCycle16` (period 48) and
       `bellCycle9` (period 39), matching `B_n % 16` and `B_n % 9` through `B_300`.
     - Universal `8 ∤ B_n`, exact parity (`n % 3 = 2`), and exact mod-4 (`n % 12 ∈ {5, 8}`).
     - Exact period-624 natural-density counts (`320 / 624` non-perfect-power, `524 / 624`
       non-square, `528 / 624` non-cube).
     - Exact integer k-th root checks across `B_0 .. B_25` (up to `B_25 = 4638590332229999353`)
       and all `9` prime `v_p = 1` witnesses embedded in the Lean proof.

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
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "BellPerfectPowerObstructions.lean"
EXPECTED_SHA256 = "578975ca29967f03e1134f3546070c0a26911da51ca7b94386fbe962f8273c6f"
NAMESPACE = "OeisA110.Track14"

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


def verify_exact_bell_math() -> tuple[bool, dict]:
    n_max = 300
    bell = [1]
    comb = [[1]]
    for n in range(n_max):
        row = comb[-1]
        bell.append(sum(row[i] * bell[n - i] for i in range(n + 1)))
        comb.append([1] + [row[i] + row[i + 1] for i in range(n)] + [1])

    cycle16 = [
        1, 1, 2, 5, 15, 4, 11, 13, 12, 11, 7, 10, 13, 5, 10, 1,
        3, 12, 15, 1, 12, 15, 11, 10, 9, 9, 2, 13, 7, 4, 3, 5,
        12, 3, 15, 10, 5, 13, 10, 9, 11, 12, 7, 9, 12, 7, 3, 10,
    ]
    cycle9 = [
        1, 1, 2, 5, 6, 7, 5, 4, 0, 6, 1, 6, 4,
        1, 7, 5, 5, 0, 4, 5, 1, 6, 6, 1, 6, 4,
        1, 1, 5, 2, 6, 4, 5, 4, 6, 3, 1, 6, 1,
    ]

    for mod_m, per_p, cyc in ((16, 48, cycle16), (9, 39, cycle9)):
        if len(cyc) != per_p or cyc[0] % mod_m != 1 % mod_m:
            return False, {"error": f"Bad cycle header for mod {mod_m}"}
        cur = list(cyc)
        for i in range(per_p):
            if cur[i] % mod_m != cyc[(i + 1) % per_p] % mod_m:
                return False, {"error": f"Diagonal mismatch mod {mod_m} at i={i}"}
            cur = [(cur[j] + cur[(j + per_p - 1) % per_p]) % mod_m for j in range(per_p)]
        if cur != cyc:
            return False, {"error": f"Shift wrap mismatch mod {mod_m}"}
        for n in range(n_max + 1):
            if bell[n] % mod_m != cyc[n % per_p]:
                return False, {"error": f"B_{n} % {mod_m} mismatch"}

    for r in range(48):
        if cycle16[r] % 8 == 0:
            return False, {"error": f"8 divides B_n at r={r}"}
        if (cycle16[r] % 2 == 0) != (r % 3 == 2):
            return False, {"error": f"even_bell_iff mismatch at r={r}"}
        if (cycle16[r] % 4 == 0) != (r % 12 in (5, 8)):
            return False, {"error": f"four_dvd_bell_iff mismatch at r={r}"}

    n_pp = 0
    n_sq = 0
    n_cb = 0
    for r in range(624):
        a = cycle16[r % 48]
        b = cycle9[r % 39]
        if (a % 4 == 2) or (b in (3, 6)) or (a == 12) or (a == 4 and b % 3 == 2):
            n_pp += 1
        if (a not in (0, 1, 4, 9)) or (b % 3 == 2):
            n_sq += 1
        if (b not in (0, 1, 8)) or (a % 2 == 0):
            n_cb += 1
    if (n_pp, n_sq, n_cb) != (320, 524, 528):
        return False, {"error": f"Unexpected mod-624 counts: {(n_pp, n_sq, n_cb)}"}

    if bell[7] != 877 or bell[10] != 115975 or bell[13] != 27644437 or bell[25] != 4638590332229999353:
        return False, {"error": "Exact Bell value mismatch"}

    for n in range(26):
        val = bell[n]
        m = 2
        while (1 << m) <= val:
            lo, hi = 1, 1
            while hi ** m < val:
                hi <<= 1
            while lo < hi:
                mid = (lo + hi) // 2
                if mid ** m < val:
                    lo = mid + 1
                else:
                    hi = mid
            if lo ** m == val:
                return False, {"error": f"B_{n} = {lo}^{m}"}
            m += 1

    vp1_wits = [(3, 5), (5, 13), (6, 7), (12, 37), (15, 5), (16, 241), (18, 7), (19, 271), (25, 13)]
    for n, p in vp1_wits:
        if not is_prime(p) or bell[n] % p != 0 or bell[n] % (p * p) == 0:
            return False, {"error": f"Invalid v_p=1 witness ({n}, {p})"}

    return True, {
        "bell_checked_through_n": n_max,
        "non_pp_mod_624": n_pp,
        "non_sq_mod_624": n_sq,
        "non_cb_mod_624": n_cb,
        "small_order_verified_through_n": 25,
        "vp1_witnesses_verified": len(vp1_wits),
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
        olean = Path(td) / "BellPerfectPowerObstructions.olean"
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
        lines = ["import BellPerfectPowerObstructions"] + [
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
    ap = argparse.ArgumentParser(description="Standalone -O-safe verifier for Module #278 (OEIS A000110).")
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

    math_ok, math_res = verify_exact_bell_math()
    if not math_ok:
        print(f"FAIL: Exact Bell verification failed: {json.dumps(math_res)}", flush=True)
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
        "exact_bell_verification": math_res,
        "lean_replayed": args.run_lean,
    }
    print(json.dumps(summary, indent=2), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
