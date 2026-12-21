"""
Independent Engine 1 Zero-Float Verifier for C_59a (1,000 Certified Decimal Digits)
===================================================================================
Bohr radius for the bidisc K_2 = C_59a (Open Problem; Boas-Khavinson 1997):
  K_2 := sup { r > 0 : ||f_r||_1 <= 1 for all analytic f : D^2 -> D }.

Standalone Windows Python + python-flint (Arb) verifier for `cert_c59a.json`.

Strict Certification Guarantees:
  1. Zero IEEE-754 floats anywhere in the verification path (enforced by AST self-audit
     and recursive JSON value-type audit + strict raw JSON parser rejecting floats).
  2. Zero `assert` statements (every proof obligation raises ValueError; immune to `python -O`).
  3. 100% Unconditional Tier-1 Upper Bound across 5 Self-Contained Proof Pillars:
       - Pillar 0: Exact parameter validity (0 < t < 1, 0 < r < 1, N >= 16, E >= 10) and
                   exact integer Pythagorean identity (q^2 - p^2)^2 + (2pq)^2 = (q^2 + p^2)^2,
                   proving U = [[c, -s], [s, c]] in O(2) is exactly unitary, hence
                   H(z,w) = (1 + i*s*(z+w) - z*w)/(1 - c*(z+w) + z*w) = v^*(I+U*Delta)(I-U*Delta)^(-1)v
                   satisfies Re H(z,w) = (1-|z|^2)|u_1|^2 + (1-|w|^2)|u_2|^2 > 0 on D^2,
                   so the finite Cayley transform f_E = (E*D - N)/(E*D + N) lies in S_2.
       - Pillar 1: Exact Wiener Banach algebra radius-of-convergence check 2*c*r + r^2 < 1,
                   closed-form Wiener norm bound ||H - 1||_r <= M_r = (2r + 2r^2)/(1 - 2cr - r^2),
                   E + 1 > M_r, and exact integer dominance strictly beating live
                   teorth/optimizationproblems main [Tir2026-59a-v3] (100d, *) and
                   unstarred [Feng2026g] (39d).
       - Pillar 2: Independent direct bivariate Cauchy series-division cross-check of
                   D*H = N and (E*D + N)*f_E = (E*D - N) through total degree 8, verifying
                   exact agreement with the recurrence and Wiener expansion.
       - Pillar 3: Full adaptive-precision rigorous Arb recurrence for
                   S_N(r) = sum_{1 <= j+k <= N} |[z^j w^k] H| r^{j+k}, certifying
                   delta_lo := lower(S_N(r) - 1) > 0 strictly.
       - Pillar 4: Explicit Finite-Schur Wiener Banach Algebra Bridge certifying
                   Lambda_E := E * (delta_lo - M_{r,hi}^2 / (E + 1 - M_{r,hi})) - 1 > 0,
                   proving ||(f_E)_r||_1 >= 1 + 2*Lambda_E / (E + 1)^2 > 1 strictly for
                   the concrete finite Schur function f_E in S_2, hence K_2 < r_ub unconditionally.
  4. Runs 10 planted adversarial negative controls proving corrupted witnesses are REJECTED.
"""
import ast
import copy
import hashlib
import json
import os
import sys
import time
from flint import arb, ctx

# Live upstream upper bounds on teorth/optimizationproblems main (5196f843, 2026-12-21):
TIR2026_V3_UB_100 = int(
    "30282527949098759482183419406317385572566727691172"
    "27532257507837938813995943003792847868638896665989"
)
TIR2026_V3_P = 100
FENG2026G_UB_39 = int("302825279490987594821834194063173855726")
FENG2026G_P = 39


def ast_self_audit(script_path):
    with open(script_path, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=script_path)
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise ValueError(f"AST audit failed: forbidden assert at line {node.lineno}")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise ValueError(f"AST audit failed: float literal at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise ValueError(f"AST audit failed: float() call at line {node.lineno}")


def reject_json_floats(obj, path="root"):
    if isinstance(obj, float):
        raise ValueError(f"JSON float detected at {path}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            reject_json_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            reject_json_floats(v, f"{path}[{i}]")


def parse_json_no_floats(raw_text):
    def _forbid_float(s):
        raise ValueError(f"JSON float literal rejected: {s}")
    return json.loads(raw_text, parse_float=_forbid_float)


def parse_exact_int(val, name):
    if isinstance(val, bool):
        raise ValueError(f"{name} must not be bool")
    if isinstance(val, int):
        return val
    if isinstance(val, str):
        s = val.strip()
        if not s:
            raise ValueError(f"{name} is empty string")
        if s[0] == "-":
            if not s[1:].isdigit():
                raise ValueError(f"{name} invalid integer string")
        elif not s.isdigit():
            raise ValueError(f"{name} invalid integer string")
        return int(s)
    raise ValueError(f"{name} invalid type {type(val)}")


def direct_series_division_crosscheck(c_num, s_num, d_pyth, r_ub_int, ten_P, E_exp, M_r_hi_val, max_deg):
    """
    Pillar 2: Independently solve D(z,w)*H(z,w) = N(z,w) and (E*D + N)*f_E = (E*D - N)
    by direct bivariate series division through total degree max_deg at precision
    2*E_exp + 80 dps (to resolve O(1/E^2) Wiener remainder cleanly without cancellation),
    and verify exact overlap with the b_{j,k} recurrence and Wiener finite-E expansion.
    """
    saved_dps = ctx.dps
    ctx.dps = 2 * E_exp + 80
    c_arb = arb(c_num) / arb(d_pyth)
    s_arb = arb(s_num) / arb(d_pyth)
    r_arb = arb(r_ub_int) / arb(ten_P)
    E_arb = arb(10 ** E_exp)
    M_r_hi = +M_r_hi_val
    z0 = arb(0)
    # Represent bivariate series up to total degree max_deg as 2D arrays of (re, im)
    H_re = [[z0] * (max_deg + 1) for _ in range(max_deg + 1)]
    H_im = [[z0] * (max_deg + 1) for _ in range(max_deg + 1)]
    # N(z,w) = 1 + i*s*(z+w) - z*w, D(z,w) = 1 - c*(z+w) + z*w
    # H[j][k] = N[j][k] + c*(H[j-1][k] + H[j][k-1]) - H[j-1][k-1]
    for n in range(max_deg + 1):
        for j in range(n + 1):
            k = n - j
            nr = arb(1) if (j == 0 and k == 0) else (arb(-1) if (j == 1 and k == 1) else z0)
            ni = s_arb if ((j == 1 and k == 0) or (j == 0 and k == 1)) else z0
            hr = nr
            hi = ni
            if j > 0:
                hr += c_arb * H_re[j - 1][k]
                hi += c_arb * H_im[j - 1][k]
            if k > 0:
                hr += c_arb * H_re[j][k - 1]
                hi += c_arb * H_im[j][k - 1]
            if j > 0 and k > 0:
                hr -= H_re[j - 1][k - 1]
                hi -= H_im[j - 1][k - 1]
            H_re[j][k] = hr
            H_im[j][k] = hi

    # Also directly divide Q_E * f_E = P_E where:
    #   Q_E = (E+1) + (-E*c + i*s)*(z+w) + (E-1)*z*w
    #   P_E = (E-1) + (-E*c - i*s)*(z+w) + (E+1)*z*w
    q0 = E_arb + 1
    q1_re = -E_arb * c_arb
    q1_im = s_arb
    q2_re = E_arb - 1

    f_re = [[z0] * (max_deg + 1) for _ in range(max_deg + 1)]
    f_im = [[z0] * (max_deg + 1) for _ in range(max_deg + 1)]
    for n in range(max_deg + 1):
        for j in range(n + 1):
            k = n - j
            pr = (E_arb - 1) if (j == 0 and k == 0) else (
                -E_arb * c_arb if ((j == 1 and k == 0) or (j == 0 and k == 1)) else (
                    E_arb + 1 if (j == 1 and k == 1) else z0
                )
            )
            pi = -s_arb if ((j == 1 and k == 0) or (j == 0 and k == 1)) else z0
            sr_acc = pr
            si_acc = pi
            if j > 0:
                sr_acc -= q1_re * f_re[j - 1][k] - q1_im * f_im[j - 1][k]
                si_acc -= q1_re * f_im[j - 1][k] + q1_im * f_re[j - 1][k]
            if k > 0:
                sr_acc -= q1_re * f_re[j][k - 1] - q1_im * f_im[j][k - 1]
                si_acc -= q1_re * f_im[j][k - 1] + q1_im * f_re[j][k - 1]
            if j > 0 and k > 0:
                sr_acc -= q2_re * f_re[j - 1][k - 1]
                si_acc -= q2_re * f_im[j - 1][k - 1]
            f_re[j][k] = sr_acc / q0
            f_im[j][k] = si_acc / q0

    if not f_re[0][0].overlaps((E_arb - 1) / (E_arb + 1)):
        ctx.dps = saved_dps
        raise ValueError("Pillar 2 failed: f_E(0,0) disagrees with (E-1)/(E+1)")
    if not f_im[0][0].overlaps(z0):
        ctx.dps = saved_dps
        raise ValueError("Pillar 2 failed: Im(f_E(0,0)) nonzero")

    # Check finite-degree sum agreement against Wiener bound
    scale_f = (2 * E_arb) / ((E_arb + 1) * (E_arb + 1))
    wiener_err = scale_f * (M_r_hi * M_r_hi) / (E_arb + 1 - M_r_hi)
    s_H_small = z0
    s_f_small = z0
    r_pow = arb(1)
    for n in range(1, max_deg + 1):
        r_pow = r_pow * r_arb
        for j in range(n + 1):
            k = n - j
            s_H_small += (H_re[j][k] * H_re[j][k] + H_im[j][k] * H_im[j][k]).sqrt() * r_pow
            s_f_small += (f_re[j][k] * f_re[j][k] + f_im[j][k] * f_im[j][k]).sqrt() * r_pow

    if not (abs(s_f_small - scale_f * s_H_small) <= wiener_err):
        ctx.dps = saved_dps
        raise ValueError("Pillar 2 failed: direct f_E division disagrees with Wiener expansion bound")

    ctx.dps = saved_dps
    return H_re, H_im


def verify_certificate_dict(cert, verbose=True):
    reject_json_floats(cert)
    if cert.get("constant") != "C_59a":
        raise ValueError(f"Unexpected constant: {cert.get('constant')}")

    P_dec = parse_exact_int(cert["target_decimal_digits"], "target_decimal_digits")
    if P_dec < 100:
        raise ValueError("target_decimal_digits too small")

    r_ub_int = parse_exact_int(cert["r_ub_num_dec"], "r_ub_num_dec")
    wt = cert["witness_t"]
    t_num = parse_exact_int(wt["t_num_dec"], "witness_t.t_num_dec")
    t_exp = parse_exact_int(wt["t_scale_dec_exp"], "witness_t.t_scale_dec_exp")
    E_exp = parse_exact_int(cert["explicit_schur_E_dec_exp"], "explicit_schur_E_dec_exp")
    N_cut = parse_exact_int(cert["cutoff_degree_N"], "cutoff_degree_N")
    work_dps = parse_exact_int(cert["work_dps"], "work_dps")
    min_row_dps = parse_exact_int(cert["min_row_dps"], "min_row_dps")

    if t_exp < 10 or E_exp < 1 or N_cut < 16:
        raise ValueError("Invalid parameter exponents or cutoff_degree_N")
    if work_dps < P_dec + 40 or min_row_dps < 25:
        raise ValueError("work_dps or min_row_dps too small")

    ten_P = 10 ** P_dec
    t_den = 10 ** t_exp
    if not (0 < t_num < t_den):
        raise ValueError("Pillar 0 failed: require 0 < t < 1 strictly")
    if not (0 < r_ub_int < ten_P):
        raise ValueError("Pillar 0 failed: require 0 < r_ub < 1 strictly")

    # Pillar 0: Exact integer Pythagorean identity proving U in O(2) is exactly unitary
    p_sq = t_num * t_num
    q_sq = t_den * t_den
    c_num = q_sq - p_sq
    s_num = 2 * t_num * t_den
    d_pyth = q_sq + p_sq
    if c_num * c_num + s_num * s_num != d_pyth * d_pyth:
        raise ValueError("Pillar 0 failed: exact integer Pythagorean identity c^2 + s^2 = 1 failed")

    # Pillar 1: Wiener Banach algebra radius-of-convergence & norm bound M_r + live dominance
    ctx.dps = work_dps
    c_arb = arb(c_num) / arb(d_pyth)
    s_arb = arb(s_num) / arb(d_pyth)
    r_arb = arb(r_ub_int) / arb(ten_P)
    E_arb = arb(10 ** E_exp)

    denom_w = 1 - 2 * c_arb * r_arb - r_arb * r_arb
    if not (denom_w > 0):
        raise ValueError("Pillar 1 failed: 2*c*r + r^2 not strictly < 1 (outside Wiener convergence disk)")

    M_r = (2 * r_arb + 2 * r_arb * r_arb) / denom_w
    M_r_hi = M_r.upper()
    if not (E_arb + 1 > M_r_hi):
        raise ValueError("Pillar 1 failed: E + 1 not strictly > M_r")

    # Exact integer live dominance checks against teorth/optimizationproblems main (5196f843)
    if not (r_ub_int * (10 ** TIR2026_V3_P) < TIR2026_V3_UB_100 * ten_P):
        raise ValueError("Pillar 1 failed: r_ub does not strictly beat live [Tir2026-59a-v3] (100d)")
    if not (r_ub_int * (10 ** FENG2026G_P) < FENG2026G_UB_39 * ten_P):
        raise ValueError("Pillar 1 failed: r_ub does not strictly beat unstarred [Feng2026g] (39d)")

    # Pillar 2: Independent direct bivariate series-division cross-check through degree 8
    H_re_chk, H_im_chk = direct_series_division_crosscheck(c_num, s_num, d_pyth, r_ub_int, ten_P, E_exp, M_r_hi, 8)

    # Pillar 3: Full adaptive-precision rigorous Arb recurrence for S_N(r)
    cr_hi = c_arb * r_arb
    sr_hi = s_arb * r_arb
    r2_hi = r_arb * r_arb

    prev2 = []
    prev1 = [arb(1)]
    total = arb(0)
    z0 = arb(0)
    r_pow_chk = arb(1)

    for n in range(1, N_cut + 1):
        dps_n = max(min_row_dps, work_dps - (518 * n) // 1000)
        ctx.dps = dps_n
        cr = +cr_hi
        sr = +sr_hi
        r2 = +r2_hi
        half = n // 2
        cur = [None] * (n + 1)
        row_sum = arb(0)
        if n <= 8:
            ctx.dps = work_dps
            r_pow_chk = r_pow_chk * r_arb
            ctx.dps = dps_n
        for j in range(0, half + 1):
            b_jm1_k = prev1[j - 1] if j > 0 else z0
            b_j_km1 = prev1[j] if j <= n - 1 else z0
            b_jm1_km1 = prev2[j - 1] if (j > 0 and j - 1 <= n - 2) else z0
            s_adj = b_jm1_k + b_j_km1
            r2_prev = r2 * b_jm1_km1
            b_jk = cr * s_adj - r2_prev
            cur[j] = b_jk
            if j != n - j:
                cur[n - j] = b_jk
            re_h = b_jk - r2_prev
            im_h = sr * s_adj
            if n <= 8:
                k = n - j
                if not re_h.overlaps(H_re_chk[j][k] * r_pow_chk):
                    raise ValueError(f"Pillar 2 failed: Re recurrence mismatch at ({j},{k})")
                if not im_h.overlaps(H_im_chk[j][k] * r_pow_chk):
                    raise ValueError(f"Pillar 2 failed: Im recurrence mismatch at ({j},{k})")
            mag = (re_h * re_h + im_h * im_h).sqrt()
            if j == n - j:
                row_sum += mag
            else:
                row_sum += mag + mag
        ctx.dps = work_dps
        total += row_sum
        prev2 = prev1
        prev1 = cur

    ctx.dps = work_dps
    diff_S = total - 1
    if not (diff_S > 0):
        raise ValueError("Pillar 3 failed: S_N(r_ub) not strictly greater than 1")
    delta_lo = arb(diff_S.lower())

    # Pillar 4: Explicit Finite-Schur Wiener Banach Algebra Bridge
    # ||(f_E)_r||_1 >= 1 + 2 * Lambda_E / (E + 1)^2 > 1
    wiener_penalty = (M_r_hi * M_r_hi) / (E_arb + 1 - M_r_hi)
    Lambda_E = E_arb * (delta_lo - wiener_penalty) - 1
    if not (Lambda_E > 0):
        raise ValueError("Pillar 4 failed: Wiener finite-E Schur bridge Lambda_E <= 0")

    if verbose:
        diff_tir = arb(TIR2026_V3_UB_100) / arb(10 ** TIR2026_V3_P) - r_arb
        r_s = str(r_ub_int)
        print(f"[Pillar 0] Exact integer Pythagorean identity c^2 + s^2 = 1 VERIFIED (c = {c_arb.str(16, radius=False)}, s = {s_arb.str(16, radius=False)})")
        print(f"[Pillar 1] 1 - 2cr - r^2 >= {denom_w.lower().str(12)} > 0, M_r <= {M_r_hi.str(12)}, E = 10^{E_exp}")
        print(f"[Pillar 1] Live improvement: [Tir2026-59a-v3] - r_ub = {diff_tir.str(12)} (+{P_dec - TIR2026_V3_P} digits)")
        print("[Pillar 2] Direct bivariate series division (D*H=N and Q_E*f_E=P_E, deg <= 8) EXACT OVERLAP PASS")
        print(f"[Pillar 3] S_N(r_ub) - 1 >= {delta_lo.str(10)} > 0 (N = {N_cut}, ball rad = {total.rad().str(5)})")
        print(f"[Pillar 4] Wiener finite-E Schur bridge: Lambda_E >= {Lambda_E.lower().str(10)} > 0 => ||(f_E)_r||_1 > 1")
        print(f"[Pillar 4] CERTIFIED 100% UNCONDITIONAL UPPER BOUND: K_2 = C_59a < 0.{r_s[:60]}...{r_s[-20:]} ({P_dec} digits)")

    return {
        "P_dec": P_dec,
        "N_cut": N_cut,
    }


def run_negative_controls(cert):
    raw_rejected = False
    try:
        parse_json_no_floats('{"x": 1.5}')
    except ValueError:
        raw_rejected = True
    if not raw_rejected:
        raise ValueError("Raw JSON float parser test failed to reject 1.5")

    controls = []

    c1 = copy.deepcopy(cert)
    c1["cutoff_degree_N"] = parse_exact_int(cert["cutoff_degree_N"], "N") / 1
    controls.append(("1_json_float_injected", c1))

    c2 = copy.deepcopy(cert)
    c2["constant"] = "C_59b"
    controls.append(("2_wrong_constant_id", c2))

    c3 = copy.deepcopy(cert)
    c3["witness_t"]["t_num_dec"] = str(10 ** int(cert["witness_t"]["t_scale_dec_exp"]))
    controls.append(("3_t_outside_unit_interval", c3))

    c4 = copy.deepcopy(cert)
    c4["r_ub_num_dec"] = str(8 * (10 ** (int(cert["target_decimal_digits"]) - 1)))
    controls.append(("4_r_outside_wiener_disk", c4))

    c5 = copy.deepcopy(cert)
    c5["r_ub_num_dec"] = str(TIR2026_V3_UB_100 * (10 ** (int(cert["target_decimal_digits"]) - TIR2026_V3_P)))
    controls.append(("5_r_not_beating_live_tir2026", c5))

    c6 = copy.deepcopy(cert)
    c6["work_dps"] = 500
    controls.append(("6_work_dps_too_small", c6))

    c7 = copy.deepcopy(cert)
    c7["cutoff_degree_N"] = 500
    controls.append(("7_N_truncated_too_early", c7))

    c8 = copy.deepcopy(cert)
    c8["r_ub_num_dec"] = str(int(cert["r_ub_num_dec"]) - 1)
    controls.append(("8_r_tightened_below_rho_star", c8))

    c9 = copy.deepcopy(cert)
    c9["witness_t"]["t_num_dec"] = str(int(cert["witness_t"]["t_num_dec"]) + (10 ** 62))
    controls.append(("9_t_perturbed_breaks_sum", c9))

    c10 = copy.deepcopy(cert)
    c10["explicit_schur_E_dec_exp"] = 900
    controls.append(("10_E_too_small_wiener_bridge_fails", c10))

    passed = 0
    for name, mutated in controls:
        rejected = False
        reason = ""
        try:
            verify_certificate_dict(mutated, verbose=False)
        except Exception as exc:
            rejected = True
            reason = str(exc)
        if not rejected:
            raise ValueError(f"Negative control {name} was NOT rejected!")
        passed += 1
        print(f"  [NEG-CTRL PASS] {name}: REJECTED ({reason})")

    print(f"[NEG-CTRL] ALL {passed}/{len(controls)} adversarial negative controls REJECTED.")


def main():
    t0 = time.perf_counter()
    script_path = os.path.abspath(__file__)
    ast_self_audit(script_path)
    print("[AST-AUDIT] PASS (0 float literals, 0 float() calls, 0 asserts)")

    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(script_path), "cert_c59a.json")
    with open(cert_path, "rb") as f:
        raw_bytes = f.read()
    sha = hashlib.sha256(raw_bytes).hexdigest()
    print(f"[CERT] {cert_path} ({len(raw_bytes)} bytes, SHA-256={sha})")

    cert = parse_json_no_floats(raw_bytes.decode("utf-8"))
    t_v0 = time.perf_counter()
    verify_certificate_dict(cert, verbose=True)
    t_v1 = time.perf_counter()
    print(f"[TIMING] Primary verification: {int((t_v1 - t_v0) * 1000)} ms")

    run_negative_controls(cert)
    t_end = time.perf_counter()
    print(f"[TIMING] Total (including AST audit + 10/10 negative controls): {int((t_end - t0) * 1000)} ms")
    print("[VERDICT] ENGINE 1 (WINDOWS PYTHON-FLINT ARB) FULL PASS.")


if __name__ == "__main__":
    main()
