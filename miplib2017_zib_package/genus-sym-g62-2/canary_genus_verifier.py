#!/usr/bin/env python3
"""Adversarial negative-control / canary suite for verify_genus_certificate.py.
Constructs 4 subtly forged certificates and proves verify_genus_certificate.py REJECTS 4/4 (with and without -O)!
"""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

BASE = Path(__file__).resolve().parent.parent
MPS = BASE / "instances" / "genus-sym-g62-2.mps.gz"
CERT = BASE / "certificates" / "genus-sym-g62-2_cert_bundle.json"
VERIFIER = BASE / "scripts" / "verify_genus_certificate.py"

bundle = json.loads(CERT.read_text())

forgeries = []

# Forgery 1: Drop 1 subtree (23/24 instead of 24/24)
b1 = copy.deepcopy(bundle)
b1["subtrees"].pop()
forgeries.append(("missing_subtree_23_of_24", b1))

# Forgery 2: Duplicate subtree 0 in place of subtree 1
b2 = copy.deepcopy(bundle)
b2["subtrees"][1] = copy.deepcopy(b2["subtrees"][0])
forgeries.append(("duplicate_subtree_k0", b2))

# Forgery 3: Tamper 1 integer multiplier beta[0] by subtracting 50000 on a single leaf so UB_exact >= 172*Q
b3 = copy.deepcopy(bundle)
# Find leaf with smallest margin (largest ub/q)
best_loc = None
best_ratio = -1.0
for si, st in enumerate(b3["subtrees"]):
    for ni, nd in enumerate(st["nodes"]):
        if nd["t"] == "L" and nd["b"]:
            ratio = nd["ub"] / nd["q"]
            if ratio > best_ratio:
                best_ratio = ratio
                best_loc = (si, ni)
si, ni = best_loc
# Zero out first nonzero beta entry on tightest leaf -> blows up surplus/UB above 172*Q!
b3["subtrees"][si]["nodes"][ni]["b"][0][1] = 0
forgeries.append(("tampered_leaf_beta_zeroed", b3))

# Forgery 4: Drop 1 permutation from an internal branch partition (incomplete branch!)
b4 = copy.deepcopy(bundle)
for st in b4["subtrees"]:
    for nd in st["nodes"]:
        if nd["t"] == "B" and len(nd["out"]) >= 2:
            nd["out"].pop()
            break
    else:
        continue
    break
forgeries.append(("incomplete_branch_partition", b4))

# Forgery 5: Negative multiplier beta = -1 on a leaf
b5 = copy.deepcopy(bundle)
for st in b5["subtrees"]:
    for nd in st["nodes"]:
        if nd["t"] == "L" and nd["b"]:
            nd["b"][0][1] = -1
            break
    else:
        continue
    break
forgeries.append(("negative_beta_multiplier", b5))

accepted = 0
with tempfile.TemporaryDirectory() as td:
    for name, fb in forgeries:
        fp = Path(td) / f"{name}.json"
        fp.write_text(json.dumps(fb))
        for flag in ([], ["-O"]):
            cmd = [sys.executable] + flag + [str(VERIFIER), str(MPS), str(fp)]
            p = subprocess.run(cmd, capture_output=True, text=True)
            mode = "-O" if flag else "std"
            ok_rej = (p.returncode != 0)
            if not ok_rej:
                accepted += 1
            err_line = (p.stderr.strip() or p.stdout.strip()).splitlines()[-1] if (p.stderr or p.stdout) else ""
            print(f"[CANARY {name:28s} {mode:3s}] rc={p.returncode} REJECTED={ok_rej} | {err_line}")

print(f"\nCANARY SUMMARY: {accepted} / {len(forgeries)*2} forged runs accepted (MUST BE 0!)")
sys.exit(0 if accepted == 0 else 1)
