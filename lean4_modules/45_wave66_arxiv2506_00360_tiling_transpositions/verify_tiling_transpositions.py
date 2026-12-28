#!/usr/bin/env python3
"""
Standalone, cross-platform, `python3 -O`-safe (zero `assert` statements) verifier for
Wave-66 Module #270 (`TilingTranspositionsObstructions.lean`, Fang-Xia Symmetric-Group
Transposition-Tiling Conjectures, `arXiv:2506.00360`).

Checks performed by default (no external dependencies beyond Python 3.9+ stdlib):
  1. Self-AST check confirming zero Python `assert` statements (`python3 -O` safe).
  2. Strict raw + comment-stripped 13-token forbidden-token scan and Unix LF check.
  3. Exact source SHA-256 verification and public theorem inventory check (`24` public theorems).
  4. Independent pure-Python mathematical verification of the certified claims:
     - Sharp `n = 3` threshold: exhaustive verification over `S_3` confirming `Tstar 3`
       (`3` transpositions) tiles `S_3` with `Y = {id, (0 1)}` (`3 * 2 = 6` unique products),
       while `|T 3| = 4` does not divide `|S_3| = 6`.
     - Signed 1-point stabilizer divisibility `n | (n - 2)!` for `Tstar n` across `4 <= n <= 25`,
       confirming non-existence at `n = 4`, `n = 5`, and every prime `p` in range.
     - Factor-2 signed stabilizer divisibility `2 * (1 + n*(n-1)/2) | (n - 1)!` for `T n` across
       `4 <= n <= 30`, confirming complete elimination of `4 <= n <= 10` (including smooth `n = 6`,
       where `16 | 6! = 720` with odd quotient `45` yet `32` does not divide `5! = 120`) and
       `12 <= n <= 17` (including prime-square `n = 16`, where `|T 16| = 121 = 11^2` yet
       `242` does not divide `15!`).
     - Constructive replay of the Schur-Vieta root-reflection witness `M = 2 * (2 * max(B, 4))!`,
       `p = minFac(1 + M*(M-1)/2)`, `n = max(M mod p, p + 1 - (M mod p))` confirming `B < n < p`
       and `p | 1 + n*(n-1)/2`.

Optional kernel replay flag:
  --run-lean       Invoke `lake env lean` with strict flags
                   (`-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true
                    -D warningAsError=true -D maxHeartbeats=400000`) and verify `#print axioms`
                   on all `24 / 24` public theorems strictly inside
                   `{propext, Classical.choice, Quot.sound}`.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import itertools
import json
import math
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "TilingTranspositionsObstructions.lean"
EXPECTED_SHA256 = "64db82d2d492f12ed75e75670b66dbe6e034c284530217ab34dea02c73ca0ede"
NAMESPACE = "Arxiv.«2506.00360».Track10"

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


def perm_mul(p: tuple[int, ...], q: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(p[q[i]] for i in range(len(p)))


def verify_math_invariants() -> tuple[bool, dict]:
    # 1. Exhaustive S_3 check for Tstar 3 tiling and T 3 non-tiling
    s3 = list(itertools.permutations(range(3)))
    tstar3 = [p for p in s3 if sum(1 for i in range(3) if p[i] != i) == 2]
    y3 = [(0, 1, 2), (1, 0, 2)]
    products = [perm_mul(x, y) for x in tstar3 for y in y3]
    s3_tstar_ok = (len(tstar3) == 3 and len(products) == 6 and set(products) == set(s3))
    s3_t_non_dvd = (len(s3) % (1 + len(tstar3)) != 0)

    # 2. Tstar n divisibility n | (n - 2)! across 4 <= n <= 25
    primes_4_25 = [5, 7, 11, 13, 17, 19, 23]
    tstar_eliminated = [n for n in range(4, 26) if math.factorial(n - 2) % n != 0]
    tstar_ok = (4 in tstar_eliminated and all(p in tstar_eliminated for p in primes_4_25))

    # 3. Strengthened T n divisibility 2 * (1 + n*(n-1)/2) | (n - 1)!
    def t_two_dvd(n: int) -> bool:
        denom = 2 * (1 + n * (n - 1) // 2)
        return math.factorial(n - 1) % denom == 0

    win_4_10_eliminated = all(not t_two_dvd(n) for n in range(4, 11))
    win_12_17_eliminated = all(not t_two_dvd(n) for n in range(12, 18))
    smooth_n6_detail = (
        (1 + 6 * 5 // 2 == 16)
        and (math.factorial(6) % 16 == 0)
        and (math.factorial(5) % 32 != 0)
    )
    sq_n16_detail = (
        (1 + 16 * 15 // 2 == 121)
        and (math.factorial(15) % 242 != 0)
    )

    # 4. Schur-Vieta root reflection witness at B = 4 (2*b = 8, H = 8! = 40320, M = 80640)
    b = 4
    h_val = math.factorial(2 * b)
    m_val = 2 * h_val
    k_val = 1 + m_val * (m_val - 1) // 2
    min_fac = k_val
    d = 2
    while d * d <= k_val:
        if k_val % d == 0:
            min_fac = d
            break
        d += 1 if d == 2 else 2
    r = m_val % min_fac
    r_ref = min_fac + 1 - r
    n_wit = max(r, r_ref)
    schur_vieta_ok = (
        min_fac > 2 * b
        and b < n_wit < min_fac
        and (1 + n_wit * (n_wit - 1) // 2) % min_fac == 0
    )

    ok = (
        s3_tstar_ok
        and s3_t_non_dvd
        and tstar_ok
        and win_4_10_eliminated
        and win_12_17_eliminated
        and smooth_n6_detail
        and sq_n16_detail
        and schur_vieta_ok
    )
    return ok, {
        "s3_tstar_tiles": s3_tstar_ok,
        "s3_t_non_tiling": s3_t_non_dvd,
        "tstar_eliminated_4_to_25": tstar_eliminated,
        "t_window_4_to_10_eliminated": win_4_10_eliminated,
        "t_window_12_to_17_eliminated": win_12_17_eliminated,
        "smooth_n6_32_ndvd_120": smooth_n6_detail,
        "prime_sq_n16_242_ndvd_15fact": sq_n16_detail,
        "schur_vieta_B4_witness": {"p": min_fac, "n": n_wit, "valid": schur_vieta_ok},
    }


def run_lean_verification(pub_thms: list[str]) -> bool:
    cmd_base = ["lake", "env", "lean"]
    with tempfile.TemporaryDirectory() as td:
        olean = Path(td) / "TilingTranspositionsObstructions.olean"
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
        lines = ["import TilingTranspositionsObstructions"] + [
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
    ap = argparse.ArgumentParser(description="Standalone -O-safe verifier for Module #270 (arXiv:2506.00360).")
    ap.add_argument("--run-lean", action="store_true", help="Also invoke `lake env lean` and `#print axioms` on all 24 theorems.")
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
    if len(pub_thms) != 24:
        print(f"FAIL: Expected 24 public theorems, found {len(pub_thms)}", flush=True)
        return 1

    math_ok, math_res = verify_math_invariants()
    if not math_ok:
        print(f"FAIL: Mathematical invariant check failed: {json.dumps(math_res)}", flush=True)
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
        "math_verification": math_res,
        "lean_replayed": args.run_lean,
    }
    print(json.dumps(summary, indent=2), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
