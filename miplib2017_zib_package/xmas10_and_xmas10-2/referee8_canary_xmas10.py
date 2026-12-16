"""Mission 1 Hostile Forged Negative Controls (13 attacks) for xmas10 & xmas10-2
under python3 -O (ZERO asserts). Uses temporary files only; immutable inputs untouched!
"""
import argparse
import copy
import gzip
import json
from pathlib import Path
import subprocess
import sys
import tempfile

SCRIPT_DIR = Path(__file__).resolve().parent
MPS_XMAS10 = Path("xmas10.mps.gz")
SOL_XMAS10 = SCRIPT_DIR / "xmas10_sol2_497.sol.gz"
CERT_PATH = SCRIPT_DIR / "xmas10_and_xmas10_2_opt497_bb_cert.json"
VERIFIER = SCRIPT_DIR / "referee8_verify_xmas10_cleanroom.py"
DP_BIN = "./referee8_dp"


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"XMAS10_CANARY_FAILURE: {msg}")


def run_verifier_opt(mps: Path, sol: Path, cert: Path, extra_code: str = "") -> tuple[int, str]:
    if extra_code:
        cmd = [sys.executable, "-O", "-c", extra_code]
    else:
        # Run verify_instance directly via -O with chosen paths (leaf 8 only if DP needed, else fails pre-DP!)
        code = (
            "import sys; from pathlib import Path; "
            f"sys.path.insert(0, {str(SCRIPT_DIR)!r}); "
            "import referee8_verify_xmas10_cleanroom as v; "
            f"v.verify_instance(Path({str(mps)!r}), Path({str(sol)!r}), Path({str(cert)!r}), "
            f"{DP_BIN!r}, '--sat-sentinel', 1, [6], True)"
        )
        cmd = [sys.executable, "-O", "-c", code]
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    tail = (proc.stderr or proc.stdout).strip().splitlines()
    msg = tail[-1] if tail else ""
    return proc.returncode, msg


def main() -> None:
    global MPS_XMAS10, SOL_XMAS10, CERT_PATH, DP_BIN
    ap = argparse.ArgumentParser(description="Referee #8 Forged Negative Controls for xmas10")
    ap.add_argument("--mps", type=Path, default=MPS_XMAS10)
    ap.add_argument("--sol", type=Path, default=SOL_XMAS10)
    ap.add_argument("--cert", type=Path, default=CERT_PATH)
    ap.add_argument("--dp-bin", default=DP_BIN)
    ap.add_argument("--out", type=Path, default=None)
    args = ap.parse_args()
    MPS_XMAS10, SOL_XMAS10, CERT_PATH, DP_BIN = args.mps, args.sol, args.cert, args.dp_bin
    cert_orig = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    mps_text = gzip.decompress(MPS_XMAS10.read_bytes()).decode("ascii")
    sol_text = gzip.decompress(SOL_XMAS10.read_bytes()).decode("ascii")

    results = []

    def record(name: str, rc: int, msg: str) -> None:
        rejected = (rc != 0)
        must(rejected, f"ATTACK {name} WAS WRONGLY ACCEPTED under python3 -O!! msg={msg}")
        print(f"  [NC REJECTED -O] {name}: rc={rc} | {msg[:150]}", flush=True)
        results.append({"attack": name, "python_mode": "-O", "rejected": rejected, "rc": rc, "reason": msg[:240]})

    with tempfile.TemporaryDirectory() as td:
        tdir = Path(td)

        # NC1: Drop 1 leaf (drop R3742_110 from root split)
        c1 = copy.deepcopy(cert_orig)
        c1["tree"]["children"].pop()
        c1["n_pruned_leaves"] = 9
        p1 = tdir / "c1.json"
        p1.write_text(json.dumps(c1), encoding="utf-8")
        rc, msg = run_verifier_opt(MPS_XMAS10, SOL_XMAS10, p1)
        record("NC1_drop_one_leaf_R3742_110", rc, msg)

        # NC2: Flip 1 branch polarity in a leaf (r15c5=0 -> r15c5=1)
        c2 = copy.deepcopy(cert_orig)
        lf0 = c2["tree"]["children"][0]["child_0"]["child_0"]
        lf0["branch_fixes"][-1][2] = 1
        p2 = tdir / "c2.json"
        p2.write_text(json.dumps(c2), encoding="utf-8")
        rc, msg = run_verifier_opt(MPS_XMAS10, SOL_XMAS10, p2)
        record("NC2_flip_branch_polarity", rc, msg)

        # NC3: Weaken R3742 in raw MPS (change E R3742 -> L R3742)
        m3 = mps_text.replace(" E  R3742", " L  R3742", 1)
        must(m3 != mps_text, "Failed to mutate R3742 sense")
        mp3 = tdir / "m3.mps.gz"
        mp3.write_bytes(gzip.compress(m3.encode("ascii"), compresslevel=1))
        rc, msg = run_verifier_opt(mp3, SOL_XMAS10, CERT_PATH)
        record("NC3_weaken_R3742_sense_E_to_L", rc, msg)

        # NC4: Inject illegal extra fixing into a leaf
        c4 = copy.deepcopy(cert_orig)
        c4["tree"]["children"][1]["branch_fixes"].append([5, 5, 0])
        p4 = tdir / "c4.json"
        p4.write_text(json.dumps(c4), encoding="utf-8")
        rc, msg = run_verifier_opt(MPS_XMAS10, SOL_XMAS10, p4)
        record("NC4_illegal_extra_branch_fix", rc, msg)

        # NC5: Violate inequality dual nonnegativity (al[0][6] = -1)
        c5 = copy.deepcopy(cert_orig)
        # Put on leaf 6 (which is evaluated!)
        c5["tree"]["children"][0]["child_1"]["child_1"]["child_0"]["multipliers_int"]["al"][0][6] = -1
        p5 = tdir / "c5.json"
        p5.write_text(json.dumps(c5), encoding="utf-8")
        rc, msg = run_verifier_opt(MPS_XMAS10, SOL_XMAS10, p5)
        record("NC5_negative_dual_al", rc, msg)

        # NC6: Violate inequality dual nonnegativity (g3[0][5] = -5)
        c6 = copy.deepcopy(cert_orig)
        c6["tree"]["children"][0]["child_1"]["child_1"]["child_0"]["multipliers_int"]["g3"][0][5] = -5
        p6 = tdir / "c6.json"
        p6.write_text(json.dumps(c6), encoding="utf-8")
        rc, msg = run_verifier_opt(MPS_XMAS10, SOL_XMAS10, p6)
        record("NC6_negative_dual_g3", rc, msg)

        # NC7: Forge const_term_scaled lower by -50000 on leaf 6
        c7 = copy.deepcopy(cert_orig)
        c7["tree"]["children"][0]["child_1"]["child_1"]["child_0"]["const_term_scaled"] -= 50000
        p7 = tdir / "c7.json"
        p7.write_text(json.dumps(c7), encoding="utf-8")
        rc, msg = run_verifier_opt(MPS_XMAS10, SOL_XMAS10, p7)
        record("NC7_forged_const_term_scaled", rc, msg)

        # NC8: Mutate 1 primal variable (delete C2 1 from primal sol -> breaks path degree and objective!)
        s8 = sol_text.replace("C2 1\n", "", 1)
        must(s8 != sol_text, "Failed to mutate primal C2")
        sp8 = tdir / "s8.sol.gz"
        sp8.write_bytes(gzip.compress(s8.encode("ascii"), compresslevel=1))
        rc, msg = run_verifier_opt(MPS_XMAS10, sp8, CERT_PATH)
        record("NC8_mutate_primal_variable", rc, msg)

        # NC9: Inject non-binary value (C2 0.5) into primal solution
        s9 = sol_text.replace("C2 1\n", "C2 0.5\n", 1)
        must(s9 != sol_text, "Failed to inject non-binary primal value")
        sp9 = tdir / "s9.sol.gz"
        sp9.write_bytes(gzip.compress(s9.encode("ascii"), compresslevel=1))
        rc, msg = run_verifier_opt(MPS_XMAS10, sp9, CERT_PATH)
        record("NC9_primal_non_binary_0_5", rc, msg)

        # NC10: Corrupt objective coefficient in raw MPS (C0 OBJ -1 -> -2)
        m10 = mps_text.replace("    C0        OBJ       -1", "    C0        OBJ       -2", 1)
        if m10 == mps_text:
            # Handle exact whitespace in MPS COLUMNS
            lines = mps_text.splitlines(keepends=True)
            done = False
            for i, ln in enumerate(lines):
                if "C0" in ln and "OBJ" in ln and "-1" in ln:
                    lines[i] = ln.replace("-1", "-2", 1)
                    done = True
                    break
            must(done, "Could not locate C0 OBJ -1 in raw MPS")
            m10 = "".join(lines)
        mp10 = tdir / "m10.mps.gz"
        mp10.write_bytes(gzip.compress(m10.encode("ascii"), compresslevel=1))
        rc, msg = run_verifier_opt(mp10, SOL_XMAS10, CERT_PATH)
        record("NC10_corrupt_mps_obj_coeff", rc, msg)

        # NC11: Swap variable sign in raw MPS R3742 (+1 -> -1 on C492)
        lines = mps_text.splitlines(keepends=True)
        done11 = False
        for i, ln in enumerate(lines):
            if "C492" in ln and "R3742" in ln:
                lines[i] = ln.replace("1", "-1", 1) if " 1" not in ln else ln.replace(" 1", " -1", 1)
                done11 = True
                break
        must(done11, "Could not locate C492 R3742 in raw MPS")
        mp11 = tdir / "m11.mps.gz"
        mp11.write_bytes(gzip.compress("".join(lines).encode("ascii"), compresslevel=1))
        rc, msg = run_verifier_opt(mp11, SOL_XMAS10, CERT_PATH)
        record("NC11_swap_R3742_variable_sign", rc, msg)

        # NC12: LIVE 4-bit C++20 DP replay forgery! Perturb mu[0][0] by +500000 on Leaf 6 (worst leaf: 497,963,355)
        # and run LIVE DP with require_exact_strip_match=False so it specifically fails the < 498,000,000 pruning bound!
        c12 = copy.deepcopy(cert_orig)
        c12["tree"]["children"][0]["child_1"]["child_1"]["child_0"]["multipliers_int"]["mu"][0][0] += 500000
        p12 = tdir / "c12.json"
        p12.write_text(json.dumps(c12), encoding="utf-8")
        code12 = (
            "import sys; from pathlib import Path; "
            f"sys.path.insert(0, {str(SCRIPT_DIR)!r}); "
            "import referee8_verify_xmas10_cleanroom as v; "
            f"v.verify_instance(Path({str(MPS_XMAS10)!r}), Path({str(SOL_XMAS10)!r}), Path({str(p12)!r}), "
            f"{DP_BIN!r}, '--sat-sentinel', 1, [6], False)"
        )
        rc, msg = run_verifier_opt(MPS_XMAS10, SOL_XMAS10, p12, extra_code=code12)
        record("NC12_live_4bit_dp_perturbed_mu_breaks_498", rc, msg)

        # NC13: Full H=17 grid payload -> triggers FATAL_INVALID_H (rc=97) overflow guard in C++20 DP binary!
        h17_payload = (
            "17 30 0 1 0 0 -1 -1\n"
            + (" ".join(["-1"] * 30) + "\n") * 17
            + (" ".join(["1"] * 30) + "\n") * 17
            + (" ".join(["1"] * 30) + "\n")
            + (" ".join(["0"] * 30) + "\n") * 2
        )
        p13 = subprocess.run([DP_BIN, "--exact-full-comp"], input=h17_payload, text=True, capture_output=True)
        must(p13.returncode == 97 and "FATAL_INVALID_H" in p13.stderr,
             f"Expected rc=97 FATAL_INVALID_H, got rc={p13.returncode} err={p13.stderr!r}")
        record("NC13_dp_binary_H17_overflow_guard", p13.returncode, (p13.stderr or p13.stdout).strip())

    out = {
        "python_optimize_flag": sys.flags.optimize,
        "total_attacks": len(results),
        "rejected_count": sum(1 for r in results if r["rejected"]),
        "accepted_count": sum(1 for r in results if not r["rejected"]),
        "attacks": results,
        "status": "ALL_FORGED_ATTACKS_REJECTED_UNDER_OPT",
    }
    if args.out is not None:
        args.out.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nXMAS10_CANARIES_DONE: {out['rejected_count']}/{out['total_attacks']} REJECTED (0 accepted under python3 -O)")


if __name__ == "__main__":
    main()
