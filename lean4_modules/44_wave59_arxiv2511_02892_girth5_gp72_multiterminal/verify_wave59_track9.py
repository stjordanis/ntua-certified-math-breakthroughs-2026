#!/usr/bin/env python3
"""
Standalone, cross-platform, `python3 -O`-safe (zero `assert` statements) verifier for
Wave-59 Module #269 (`GirthFiveAndMultiTerminalObstructions.lean`, Lužar-Soták Problems 5.1 & 5.2,
`arXiv:2511.02892`).

Checks performed by default (no external dependencies beyond Python 3.9+ stdlib):
  1. Strict raw + comment-stripped 13-token forbidden-token scan and Unix LF check.
  2. Exact source SHA-256 verification and public theorem inventory check (`38` public theorems).
  3. Independent pure-Python mathematical verification directly from the ordered adjacency tables
     in `GirthFiveAndMultiTerminalObstructions.lean`:
     - `G10a`, `G10b`, `G10c`: 10v, 15e, 3-regular, connected, 0 bridges, 0 cut vertices,
       ordered triangle counts `18`, `12`, `6`, diamond counts `1`, `0`, `0`, and `0` arbitrary-
       colour 2-homogeneous proper colourings via exact canonical RGS backtracking.
     - `GP72`: 14v, 21e, 3-regular, connected, 0 bridges, 0 cut vertices, 0 triangles, 0 diamonds,
       0 4-cycles, valid 5-cycle `0-1-2-9-7-0`, exact girth `5`, identical to canonical `GP(7, 2)`,
       and `0` arbitrary-colour 2-homogeneous proper colourings via exact canonical RGS backtracking.
     - `L21 = G22 - w` explicit non-vacuity witness confirming properness and 2-homogeneity on all
       18 internal prism vertices with pairwise-distinct hub colours.

Optional kernel replay flags:
  --run-lean       Invoke `lake env lean` (or `--lean-cmd`) with strict flags
                   (`-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true
                    -D warningAsError=true -D maxHeartbeats=400000`) and verify `#print axioms`
                   on all `38 / 38` public theorems strictly inside
                   `{propext, Classical.choice, Quot.sound}`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from collections import deque
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "GirthFiveAndMultiTerminalObstructions.lean"
EXPECTED_SHA256 = "7c00eba31c18beb487b5ac60485b55879b93a8cf2fe305894c947d44710ee82b"
NAMESPACE = "Arxiv.«2511.02892».Track9"

FORBIDDEN_TOKENS = [
    "sorry", "admit", "native_decide", "Lean.ofReduceBool", "Lean.trustCompiler",
    "set_option", "axiom", "unsafe", "implemented_by", "extern", "partial", "opaque", "sorryAx",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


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


def parse_ordered_edges(src: str, def_name: str, n: int) -> list[tuple[int, int]]:
    m = re.search(
        rf"private def {re.escape(def_name)}\s*:\s*ℕ → ℕ → Bool\s*\n(.*?)\n\s*\|\s*_, _ => false",
        src,
        re.S,
    )
    if not m:
        raise ValueError(f"Definition not found: {def_name}")
    pairs = re.findall(r"\|\s*(\d+)\s*,\s*(\d+)", m.group(1))
    edges: list[tuple[int, int]] = []
    for a_s, b_s in pairs:
        a, b = int(a_s), int(b_s)
        if not (0 <= a < n and 0 <= b < n and a < b):
            raise ValueError(f"Invalid ordered edge ({a}, {b}) in {def_name}")
        edges.append((a, b))
    return edges


def analyze_graph(name: str, n: int, edges: list[tuple[int, int]]) -> dict:
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    degs = [len(adj[v]) for v in range(n)]

    seen = {0}
    q = deque([0])
    while q:
        cur = q.popleft()
        for nxt in adj[cur]:
            if nxt not in seen:
                seen.add(nxt)
                q.append(nxt)
    connected = (len(seen) == n)

    bridges = []
    for u, v in edges:
        s2 = {u}
        q2 = deque([u])
        while q2:
            cur = q2.popleft()
            for nxt in adj[cur]:
                if (cur == u and nxt == v) or (cur == v and nxt == u):
                    continue
                if nxt not in s2:
                    s2.add(nxt)
                    q2.append(nxt)
        if v not in s2:
            bridges.append((u, v))

    cut_vertices = []
    for cut in range(n):
        start = 1 if cut == 0 else 0
        s2 = {start}
        q2 = deque([start])
        while q2:
            cur = q2.popleft()
            for nxt in adj[cur]:
                if nxt != cut and nxt not in s2:
                    s2.add(nxt)
                    q2.append(nxt)
        if len(s2) != n - 1:
            cut_vertices.append(cut)

    ordered_tri = 0
    for a in range(n):
        for b in adj[a]:
            for c in adj[b]:
                if c in adj[a]:
                    ordered_tri += 1

    diamonds = 0
    for u, v in edges:
        k = len(adj[u] & adj[v])
        if k >= 2:
            diamonds += k * (k - 1) // 2

    c4_dir = 0
    for a in range(n):
        for b in adj[a]:
            for c in adj[b]:
                if c == a:
                    continue
                for d in adj[c]:
                    if d != b and d in adj[a]:
                        c4_dir += 1

    girth = 10**9
    for start in range(n):
        dist = [-1] * n
        parent = [-1] * n
        dist[start] = 0
        q = deque([start])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    parent[v] = u
                    q.append(v)
                elif parent[u] != v:
                    cand = dist[u] + dist[v] + 1
                    if cand < girth:
                        girth = cand

    adj_list = [sorted(adj[v]) for v in range(n)]
    order = []
    seen_o = {0}
    qo = deque([0])
    while qo:
        u = qo.popleft()
        order.append(u)
        for w in adj_list[u]:
            if w not in seen_o:
                seen_o.add(w)
                qo.append(w)

    col = [-1] * n
    nodes = 0
    sols = 0

    def valid_partial(v: int) -> bool:
        cv = col[v]
        for u in adj_list[v]:
            if col[u] == cv:
                return False
        for u in adj_list[v]:
            cols_u = [col[w] for w in adj_list[u] if col[w] != -1]
            s = set(cols_u)
            if len(s) > 2:
                return False
            if len(cols_u) == len(adj_list[u]) and len(s) != 2:
                return False
        cols_v = [col[w] for w in adj_list[v] if col[w] != -1]
        sv = set(cols_v)
        if len(sv) > 2:
            return False
        if len(cols_v) == len(adj_list[v]) and len(sv) != 2:
            return False
        return True

    def dfs(idx: int, next_new_col: int) -> None:
        nonlocal nodes, sols
        if sols > 0:
            return
        if idx == n:
            sols += 1
            return
        nodes += 1
        v = order[idx]
        for c_val in range(next_new_col + 1):
            col[v] = c_val
            if valid_partial(v):
                dfs(idx + 1, next_new_col + (1 if c_val == next_new_col else 0))
                if sols > 0:
                    return
        col[v] = -1

    dfs(0, 0)
    return {
        "name": name,
        "n": n,
        "m": len(edges),
        "is_3_regular": all(d == 3 for d in degs),
        "connected": connected,
        "bridge_count": len(bridges),
        "cut_vertex_count": len(cut_vertices),
        "ordered_triangle_count": ordered_tri,
        "diamond_count": diamonds,
        "unordered_c4_count": c4_dir // 8,
        "exact_girth": girth,
        "arbitrary_colour_2hom_solutions": sols,
        "rgs_nodes": nodes,
    }


def check_l21_non_vacuity() -> bool:
    l21_edges = []
    for base, hu, hv in [(3, 0, 1), (9, 0, 2), (15, 1, 2)]:
        a, b, c0, d, e, f = base, base + 1, base + 2, base + 3, base + 4, base + 5
        l21_edges.extend([
            (d, e), (d, f), (e, f),
            (c0, a), (c0, b), (c0, f),
            (a, d), (b, e),
            (a, hu), (b, hv),
        ])
    l21_adj = [set() for _ in range(21)]
    for u, v in l21_edges:
        l21_adj[u].add(v)
        l21_adj[v].add(u)
    l21_col = [0, 1, 2] + [-1] * 18
    for base, hu, hv in [(3, 0, 1), (9, 0, 2), (15, 1, 2)]:
        a, b, c0, d, e, f = base, base + 1, base + 2, base + 3, base + 4, base + 5
        cu, cv = l21_col[hu], l21_col[hv]
        x = [k for k in range(4) if k not in (cu, cv)][0]
        l21_col[d] = x
        l21_col[e] = cv
        l21_col[f] = cu
        l21_col[c0] = x
        l21_col[b] = cu
        l21_col[a] = cv
    proper = all(l21_col[u] != l21_col[v] for u, v in l21_edges)
    hom18 = all(len({l21_col[w] for w in l21_adj[v]}) == 2 for v in range(3, 21))
    return proper and hom18 and len(set(l21_col[:3])) == 3


def run_lean_verification(pub_thms: list[str]) -> bool:
    cmd_base = ["lake", "env", "lean"]
    cp = subprocess.run(
        [
            *cmd_base,
            "-D", "autoImplicit=false",
            "-D", "relaxedAutoImplicit=false",
            "-D", "pp.unicode.fun=true",
            "-D", "warningAsError=true",
            "-D", "maxHeartbeats=400000",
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
    with tempfile.TemporaryDirectory() as td:
        olean = Path(td) / "GirthFiveAndMultiTerminalObstructions.olean"
        cp_o = subprocess.run(
            [*cmd_base, f"--root={HERE}", "-o", str(olean), str(LEAN_FILE)],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        if cp_o.returncode != 0:
            print(f"FAIL: Lean olean build rc={cp_o.returncode}", flush=True)
            return False
        ax_file = Path(td) / "check_axioms.lean"
        lines = ["import GirthFiveAndMultiTerminalObstructions"] + [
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
    ap = argparse.ArgumentParser(description="Standalone -O-safe verifier for Module #269 (GP72 & Order-10 Multiplicity).")
    ap.add_argument("--run-lean", action="store_true", help="Also invoke `lake env lean` and `#print axioms` on all 38 theorems.")
    args = ap.parse_args()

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

    src = raw.decode("utf-8")
    pub_thms = re.findall(r"^(?:theorem|lemma)\s+([A-Za-z0-9_']+)", src, re.M)
    if len(pub_thms) != 38:
        print(f"FAIL: Expected 38 public theorems, found {len(pub_thms)}", flush=True)
        return 1

    expected = {
        "G10a": (10, 15, 18, 1, 3),
        "G10b": (10, 15, 12, 0, 3),
        "G10c": (10, 15, 6, 0, 3),
        "GP72": (14, 21, 0, 0, 5),
    }
    results = {}
    for name, (n, m_exp, tri_exp, dia_exp, g_exp) in expected.items():
        edges = parse_ordered_edges(src, f"adj_{name}_Ord", n)
        res = analyze_graph(name, n, edges)
        results[name] = res
        ok = (
            res["m"] == m_exp
            and res["is_3_regular"]
            and res["connected"]
            and res["bridge_count"] == 0
            and res["cut_vertex_count"] == 0
            and res["ordered_triangle_count"] == tri_exp
            and res["diamond_count"] == dia_exp
            and res["exact_girth"] == g_exp
            and res["arbitrary_colour_2hom_solutions"] == 0
        )
        if name == "GP72":
            canon_gp72 = set()
            for i in range(7):
                u, v = i, (i + 1) % 7
                canon_gp72.add((min(u, v), max(u, v)))
                canon_gp72.add((i, i + 7))
                a, b = 7 + i, 7 + ((i + 2) % 7)
                canon_gp72.add((min(a, b), max(a, b)))
            ok = ok and (res["unordered_c4_count"] == 0) and (set(edges) == canon_gp72)
        if not ok:
            print(f"FAIL: Mathematical verification failed for {name}: {json.dumps(res)}", flush=True)
            return 1

    if not check_l21_non_vacuity():
        print("FAIL: L21 non-vacuity check failed!", flush=True)
        return 1

    if args.run_lean:
        if not run_lean_verification(pub_thms):
            return 1

    summary = {
        "status": "PASS",
        "source_sha256": sha,
        "public_theorems": len(pub_thms),
        "hygiene": hygiene,
        "graphs": results,
        "l21_non_vacuity": True,
        "lean_replayed": args.run_lean,
    }
    print(json.dumps(summary, indent=2), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
