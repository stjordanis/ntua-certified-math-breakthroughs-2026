#!/usr/bin/env python3
"""
Standalone, cross-platform, zero-float, `python3 -O`-safe (zero `assert` statements) verifier
for Wave-68 Module #275 (`VanDamHaemersSpectralGraphs.lean`, Spectral Invariants, Four Infinite
Spectrum-Determined Families, Complete Small-Order Classification `n <= 4`, and Sharp `n >= 5`
Non-DS Threshold for the van Dam-Haemers Conjecture, `arXiv:2309.09788`).

Checks performed by default (no external dependencies beyond Python 3.9+ stdlib):
  1. Self-AST check confirming zero Python `assert` statements (`python3 -O` safe).
  2. Strict raw + comment-stripped 14-token forbidden-token scan and Unix LF check.
  3. Exact source SHA-256 verification and public theorem inventory check (`19` public theorems).
  4. Independent pure-Python exact integer Faddeev-LeVerrier (zero floating-point) verification
     across all `1,100` labeled simple graphs (`53` unlabeled isomorphism classes) on `0 <= n <= 5`:
     - Principal-minor coefficient identities `c_{n-1} = 0` (`n >= 1`), `c_{n-2} = -|E(G)|`
       (`n >= 2`), and `c_{n-3} = -2 * |K_3(G)|` (`n >= 3`).
     - Complete small-order DS resolution for all graphs on `0 <= n <= 4`, confirming exact
       `(determinedSpectra n).ncard = 1, 1, 2, 4, 11`.
     - Collatz-Sinogowitz Saltire cospectral non-isomorphic pair `K_{1,4}` vs `C_4 u K_1` at `n = 5`
       with shared polynomial `X^5 - 4 * X^3`, confirming `(determinedSpectra 5).ncard = 32` out of
       `34` isomorphism classes and isolated-vertex padding non-DS persistence for `n = 6, 7`.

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
LEAN_FILE = HERE / "VanDamHaemersSpectralGraphs.lean"
EXPECTED_SHA256 = "e849d3d911abd9fa328f9a41439e8825b13b7fd2af6a3a98888074ae27f61b74"
NAMESPACE = "Arxiv.«2309.09788».Track12"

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


def int_charpoly_faddeev(adj: list[list[int]]) -> tuple[int, ...]:
    n = len(adj)
    if n == 0:
        return (1,)
    coeffs_high_to_low = [1]
    b_mat = [[0] * n for _ in range(n)]
    for step in range(1, n + 1):
        if step == 1:
            b_mat = [row[:] for row in adj]
        else:
            prev_c = coeffs_high_to_low[-1]
            shifted = [
                [b_mat[r][c] + (prev_c if r == c else 0) for c in range(n)]
                for r in range(n)
            ]
            b_mat = [
                [sum(adj[r][mid] * shifted[mid][c] for mid in range(n)) for c in range(n)]
                for r in range(n)
            ]
        tr = sum(b_mat[i][i] for i in range(n))
        if tr % step != 0:
            raise ValueError("Non-integer Faddeev division")
        coeffs_high_to_low.append(-(tr // step))
    return tuple(reversed(coeffs_high_to_low))


def verify_exact_spectral_graph_math() -> tuple[bool, dict]:
    ds_counts_by_n: dict[int, int] = {}
    iso_classes_by_n: dict[int, int] = {}
    total_labeled = 0

    for n in range(0, 6):
        pairs = list(itertools.combinations(range(n), 2))
        triples = list(itertools.combinations(range(n), 3))
        perms = list(itertools.permutations(range(n)))
        pair_bit = {pair: idx for idx, pair in enumerate(pairs)}
        num_masks = 1 << len(pairs)
        total_labeled += num_masks

        poly_of_canon: dict[int, tuple[int, ...]] = {}
        for mask in range(num_masks):
            best = mask
            for pi in perms:
                relabeled = 0
                for b_idx, (u, v) in enumerate(pairs):
                    if (mask >> b_idx) & 1:
                        a, b = pi[u], pi[v]
                        if a > b:
                            a, b = b, a
                        relabeled |= 1 << pair_bit[(a, b)]
                if relabeled < best:
                    best = relabeled
            if best not in poly_of_canon:
                adj = [[0] * n for _ in range(n)]
                edge_cnt = 0
                for b_idx, (u, v) in enumerate(pairs):
                    if (best >> b_idx) & 1:
                        adj[u][v] = 1
                        adj[v][u] = 1
                        edge_cnt += 1
                tri_cnt = sum(
                    1 for (a, b, c) in triples if adj[a][b] and adj[a][c] and adj[b][c]
                )
                poly = int_charpoly_faddeev(adj)
                if n >= 1 and poly[n - 1] != 0:
                    return False, {"error": f"c_{{n-1}} != 0 at n={n}"}
                if n >= 2 and poly[n - 2] != -edge_cnt:
                    return False, {"error": f"c_{{n-2}} != -|E| at n={n}"}
                if n >= 3 and poly[n - 3] != -2 * tri_cnt:
                    return False, {"error": f"c_{{n-3}} != -2|K_3| at n={n}"}
                poly_of_canon[best] = poly

        poly_freq: dict[tuple[int, ...], int] = {}
        for poly in poly_of_canon.values():
            poly_freq[poly] = poly_freq.get(poly, 0) + 1

        iso_classes_by_n[n] = len(poly_of_canon)
        ds_counts_by_n[n] = sum(1 for freq in poly_freq.values() if freq == 1)

    if [ds_counts_by_n[n] for n in range(5)] != [1, 1, 2, 4, 11]:
        return False, {"error": f"Unexpected determinedSpectra n<=4: {ds_counts_by_n}"}
    if iso_classes_by_n[5] != 34 or ds_counts_by_n[5] != 32:
        return False, {"error": f"Unexpected n=5 counts: iso={iso_classes_by_n[5]}, ds={ds_counts_by_n[5]}"}

    # Isolated-vertex padded Saltire check for n = 5, 6, 7
    for n_pad in (5, 6, 7):
        star_adj = [[0] * n_pad for _ in range(n_pad)]
        for leaf in (1, 2, 3, 4):
            star_adj[0][leaf] = 1
            star_adj[leaf][0] = 1
        cyc_adj = [[0] * n_pad for _ in range(n_pad)]
        for u, v in ((0, 1), (1, 2), (2, 3), (3, 0)):
            cyc_adj[u][v] = 1
            cyc_adj[v][u] = 1
        p_star = int_charpoly_faddeev(star_adj)
        p_cyc = int_charpoly_faddeev(cyc_adj)
        expected = tuple(
            1 if idx == n_pad else (-4 if idx == n_pad - 2 else 0)
            for idx in range(n_pad + 1)
        )
        if p_star != expected or p_cyc != expected:
            return False, {"error": f"Padded Saltire charpoly mismatch at n={n_pad}"}

    return True, {
        "labeled_graphs_verified_n_0_to_5": total_labeled,
        "unlabeled_classes_n_0_to_5": {str(k): v for k, v in iso_classes_by_n.items()},
        "determined_spectra_ncard_n_0_to_5": {str(k): v for k, v in ds_counts_by_n.items()},
        "saltire_padded_verified_n_5_6_7": True,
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
        olean = Path(td) / "VanDamHaemersSpectralGraphs.olean"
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
        lines = ["import VanDamHaemersSpectralGraphs"] + [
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
    ap = argparse.ArgumentParser(description="Standalone -O-safe verifier for Module #275 (arXiv:2309.09788).")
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

    math_ok, math_res = verify_exact_spectral_graph_math()
    if not math_ok:
        print(f"FAIL: Exact spectral graph verification failed: {json.dumps(math_res)}", flush=True)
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
        "exact_spectral_verification": math_res,
        "lean_replayed": args.run_lean,
    }
    print(json.dumps(summary, indent=2), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
