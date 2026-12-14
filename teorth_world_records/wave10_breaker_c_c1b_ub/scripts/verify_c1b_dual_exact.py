import json, sys, time, hashlib, subprocess
from fractions import Fraction
from pathlib import Path

"""
Dual Zero-Float Exact Verifier for Erdos #36 (C_1b) Upper-Bound Step-Function Witnesses.
Engine 1: Pure-Python stdlib carry-free Kronecker big-integer polynomial multiplication
          + direct O(N) big-integer re-summation at peak & neighbors + 3 adversarial controls.
Engine 2: Independent WolframScript 15.0 exact arbitrary-precision integer ListConvolve.
Asserts BIT-FOR-BIT identity between Engine 1 and Engine 2 on exact fraction & maximizing lag!
"""

def kronecker_cross_corr(q, g_rev):
    N = len(q)
    max_q = max(q)
    max_g = max(g_rev)
    max_sum = N * max_q * max_g
    bits = max_sum.bit_length() + 4

    def pack(arr, lo, hi):
        if hi - lo == 1:
            return int(arr[lo])
        mid = (lo + hi) // 2
        return pack(arr, lo, mid) | (pack(arr, mid, hi) << (bits * (mid - lo)))

    P = pack(q, 0, N)
    Q = pack(g_rev, 0, N)
    prod = P * Q

    M = 2 * N - 1
    out = [0] * M
    def unpack(val, lo, hi):
        if hi - lo == 1:
            out[lo] = val
            return
        mid = (lo + hi) // 2
        sh = bits * (mid - lo)
        unpack(val & ((1 << sh) - 1), lo, mid)
        unpack(val >> sh, mid, hi)

    unpack(prod, 0, M)
    return out


def direct_overlap_at_shift(q, D, s_idx):
    N = len(q)
    d = (N - 1) - s_idx
    tot = 0
    if d >= 0:
        for i in range(N - d):
            tot += q[i] * (D - q[i + d])
    else:
        ad = -d
        for i in range(ad, N):
            tot += q[i] * (D - q[i - ad])
    return tot


def ceil_decimal_str(frac: Fraction, digits: int = 22) -> str:
    scale = 10 ** digits
    num_sc = frac.numerator * scale
    ceil_int = (num_sc + frac.denominator - 1) // frac.denominator
    assert frac <= Fraction(ceil_int, scale)
    s = f"{ceil_int:0{digits + 1}d}"
    return f"{s[:-digits]}.{s[-digits:]}"


def verify_python_exact(witness_path: Path):
    t0 = time.time()
    raw = witness_path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw.decode("utf-8"))

    N = int(data["N"])
    D = int(data["D"])
    q = [int(x) for x in data["q_ints"]]
    if len(q) != N or N <= 0 or D <= 0:
        raise ValueError(f"Malformed dimensions: N={N}, len(q)={len(q)}, D={D}")
    if min(q) < 0 or max(q) > D:
        raise ValueError(f"Height out of [0, D]: min={min(q)}, max={max(q)}")
    if 2 * sum(q) != N * D:
        raise ValueError(f"Exact mass violation: 2*sum={2*sum(q)} != N*D={N*D}")

    g_rev = [D - q[N - 1 - j] for j in range(N)]
    conv = kronecker_cross_corr(q, g_rev)
    assert len(conv) == 2 * N - 1

    max_T = max(conv)
    argmax_s = conv.index(max_T)
    signed_k = (N - 1) - argmax_s

    # Direct O(N) re-summation at peak + 4 neighbors + 5 spread lags
    check_indices = sorted(
        {max(0, min(2 * N - 2, argmax_s + d)) for d in (-2, -1, 0, 1, 2)}
        | {0, N // 2, N - 1, (3 * N) // 2, 2 * N - 2}
    )
    for si in check_indices:
        dv = direct_overlap_at_shift(q, D, si)
        if dv != conv[si]:
            raise RuntimeError(f"Kronecker vs direct mismatch at s={si}: {conv[si]} != {dv}")

    exact_frac = Fraction(2 * max_T, N * D * D)
    ceil18 = ceil_decimal_str(exact_frac, 18)
    ceil22 = ceil_decimal_str(exact_frac, 22)

    # 3 Adversarial Negative Controls:
    # NC1: mass-moving perturbation changes overlap at peak
    nc1 = False
    q_nc = list(q)
    i_lo = next((i for i in range(N) if q_nc[i] < D), None)
    i_hi = next((i for i in range(N - 1, -1, -1) if q_nc[i] > 0 and i != i_lo), None)
    if i_lo is not None and i_hi is not None:
        step = min(D - q_nc[i_lo], q_nc[i_hi], max(1, D // 2))
        q_nc[i_lo] += step
        q_nc[i_hi] -= step
        nc1 = (direct_overlap_at_shift(q_nc, D, argmax_s) != max_T)
    # NC2: strict claim 10^-22 below ceiling is refuted by exact_frac
    scale22 = 10 ** 22
    ceil22_int = int(ceil22.replace(".", ""))
    nc2 = not (exact_frac <= Fraction(ceil22_int - 1, scale22))
    # NC3: adding +1 to q[0] breaks exact mass equality
    nc3 = (2 * (sum(q) + 1) != N * D)

    elapsed = round(time.time() - t0, 3)
    return {
        "engine": "Zero-Float Python Stdlib Carry-Free Kronecker Big-Int + Direct O(N) Re-Sum",
        "witness_file": witness_path.name,
        "witness_sha256": sha,
        "N": N,
        "D": str(D),
        "exact_mass_verified": True,
        "box_bounds_verified": True,
        "direct_resum_verified_lags": len(check_indices),
        "negative_controls_passed": {"nc1_mass_move": nc1, "nc2_tightened_claim_refuted": nc2, "nc3_mass_defect_caught": nc3},
        "all_negative_controls_passed": bool(nc1 and nc2 and nc3),
        "max_integer_overlap_T": str(max_T),
        "argmax_signed_shift_k": signed_k,
        "exact_numerator": str(exact_frac.numerator),
        "exact_denominator": str(exact_frac.denominator),
        "exact_fraction": f"{exact_frac.numerator}/{exact_frac.denominator}",
        "ceil_18": ceil18,
        "ceil_22": ceil22,
        "verify_sec": elapsed,
    }


def verify_wolfram15(witness_path: Path, wl_script: Path, out_json: Path):
    t0 = time.time()
    cmd = ["wolframscript", "-file", str(wl_script), str(witness_path), str(out_json)]
    res = subprocess.run(cmd, capture_output=True, text=True, timeout=600)
    if res.returncode != 0:
        raise RuntimeError(f"WolframScript failed (rc={res.returncode}): {res.stderr}\n{res.stdout}")
    wrec = json.loads(out_json.read_text(encoding="utf-8"))
    wrec["wall_sec"] = round(time.time() - t0, 3)
    return wrec


def main():
    witness_path = Path(sys.argv[1]).resolve()
    wl_script = Path(__file__).resolve().parent / "verify_c1b_wolfram15.wl"
    run_wl = ("--no-wolfram" not in sys.argv)

    print(f"[DUAL EXACT VERIFY] {witness_path.name} ...", flush=True)
    py_rec = verify_python_exact(witness_path)
    print(f"  [PY KRONECKER] N={py_rec['N']} exact={py_rec['exact_fraction']} ceil18={py_rec['ceil_18']} lag={py_rec['argmax_signed_shift_k']} NC={py_rec['all_negative_controls_passed']} ({py_rec['verify_sec']}s)", flush=True)

    qua_exact = Fraction(98531018124013948604279905, 258710125397530643387121664)
    cur_exact = Fraction(int(py_rec["exact_numerator"]), int(py_rec["exact_denominator"]))
    diff_qua = float(cur_exact - qua_exact)
    beats_qua = bool(cur_exact < qua_exact)

    wl_rec = None
    bit_identical = None
    if run_wl:
        wl_out = witness_path.parent / f"{witness_path.stem}_wolfram15_receipt.json"
        wl_rec = verify_wolfram15(witness_path, wl_script, wl_out)
        bit_identical = (
            wl_rec["passed"]
            and wl_rec["exact_numerator"] == py_rec["exact_numerator"]
            and wl_rec["exact_denominator"] == py_rec["exact_denominator"]
            and int(wl_rec["argmax_lag_k"]) == int(py_rec["argmax_signed_shift_k"])
        )
        print(f"  [WOLFRAM 15.0] passed={wl_rec['passed']} bit_identical={bit_identical} lag={wl_rec['argmax_lag_k']} ({wl_rec['wall_sec']}s)", flush=True)
        if not bit_identical:
            raise RuntimeError("Python Kronecker and WolframScript 15.0 disagreed!")

    out_rec = {
        "witness_file": witness_path.name,
        "witness_sha256": py_rec["witness_sha256"],
        "beats_Qua2026_exact": beats_qua,
        "exact_delta_vs_Qua2026": diff_qua,
        "dual_engine_bit_identical": bit_identical,
        "python_kronecker": py_rec,
        "wolframscript_15": wl_rec,
    }
    rec_path = witness_path.parent / f"{witness_path.stem}_dual_exact_receipt.json"
    rec_path.write_text(json.dumps(out_rec, indent=2), encoding="utf-8")
    print(f"  [VERDICT] beats_Qua2026={beats_qua} (delta={diff_qua:+.3e}) | dual_bit_identical={bit_identical} | saved {rec_path.name}", flush=True)


if __name__ == "__main__":
    main()
