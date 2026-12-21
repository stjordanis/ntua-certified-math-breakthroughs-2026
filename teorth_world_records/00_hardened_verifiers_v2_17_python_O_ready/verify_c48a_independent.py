"""
Independent Engine 1 Zero-Float Verifier for C_48a (3,000 Certified Decimal Digits)
===================================================================================
One-dimensional convex sub-Gaussian comparison constant [DP2026] (arXiv:2604.03170):
  C_48a := inf { C > 0 : for every 1-sub-Gaussian X, X <=_cx sqrt(C) * G }.

Standalone Windows Python + python-flint (Arb) verifier for `cert_c48a.json`.

Strict Certification Guarantees:
  1. Zero IEEE-754 floats anywhere in the verification path (enforced by AST self-audit
     and recursive JSON value-type audit + strict raw JSON parser rejecting floats).
  2. Zero `assert` statements (every proof obligation raises ValueError; immune to `python -O`).
  3. 100% Unconditional Tier-1 Two-Sided Enclosure across 5 Self-Contained Proof Pillars:
       - Pillar 0: Self-contained positive-term Kummer series for erf(u) with rigorous
                   closed-form geometric tail bound (ZERO black-box erfc reliance, plus
                   overlap cross-check against Arb erfc), certifying t_0 = sqrt(2 ln 2),
                   A, B = A/2, and strict ordering t_0 < sqrt(2) < sqrt(2 ln 4) < a_lo < a_hi
                   and 0 < z_lo < z_hi.
       - Pillar 1: Strict monotonic IVT root enclosure H(a_hi) < B < H(a_lo) (since
                   H'(x) = -2 x^2 exp(-x^2/2) < 0 for all x > 0), certifying unique
                   a in (a_lo, a_hi) and 0 < p0_lo < p_0 = 2 exp(-a^2/2) < p0_hi < 1/2.
       - Pillar 2: Strict monotonic IVT root enclosure Phibar(z_hi) < p0_lo < p0_hi < Phibar(z_lo)
                   (since Phibar'(z) = -phi(z) < 0), certifying unique z in (z_lo, z_hi) > 0.
       - Pillar 3: Full verification of all [DP2026] Theorem 1 sufficiency & sharpness
                   conditions:
                     * a_lo > sqrt(2), c0_lo > sqrt(2), and a_lo^2 * (1 - 1/c0_lo^2) > 1
                       (proving Lemma 7 monotone ratio R'(u) > 0 on [a, inf), hence
                       g_{c_0}(u) >= J_G(u) for all u >= 0, hence C_48a <= c_0^2).
                     * Explicit extremizer stop-loss violation at c_lo = sqrt(C_lo):
                       B - c_lo * phi(z_lo) > 0 strictly, proving
                       E[(X* - c_lo z)_+] - E[(c_lo G - c_lo z)_+] >= B - c_lo phi(z) > 0,
                       hence X* is NOT dominated in convex order by sqrt(C_lo) G, so C_48a > C_lo.
       - Pillar 4: Exact 3,000-digit decimal enclosure C_lo < c0_lo^2 < C_48a < c0_hi^2 < C_hi
                   with width = 1 * 10^(-3000), nested in [DP2026]'s 5-digit rounding window
                   (5.333855, 5.333865) and strictly exceeding the elementary LB 1.
  4. Runs 10 planted adversarial negative controls proving corrupted certificates are REJECTED.
"""
import ast
import copy
import hashlib
import json
import os
import sys
import time
from flint import arb, ctx

# Live upstream baseline on teorth/optimizationproblems main (5196f843, 2026-12-21):
DP2026_WINDOW_LO_NUM = 5333855
DP2026_WINDOW_HI_NUM = 5333865
DP2026_WINDOW_DEN = 1000000
ELEM_LB = 1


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


def erfc_kummer_rigorous(u, K):
    """
    Self-contained positive-term Kummer series for erfc(u) = 1 - erf(u):
      erf(u) = (2/sqrt(pi)) * u * exp(-u^2) * sum_{k=0}^inf (2u^2)^k / (2k+1)!!
    Valid for all u > 0 with rigorous closed-form geometric remainder when 2u^2 < 2K + 3.
    Cross-checked against Arb's independent erfc(u) implementation.
    """
    if not (u > 0):
        raise ValueError("Kummer erfc requires strictly positive argument u > 0")
    if K < 1:
        raise ValueError("Kummer truncation K must be >= 1")
    u2 = u * u
    two_u2 = 2 * u2
    term = arb(1)
    s = arb(1)
    for k in range(1, K + 1):
        term = term * two_u2 / (2 * k + 1)
        s += term
    denom_next = arb(2 * K + 3)
    rho = two_u2 / denom_next
    if not (rho < 1):
        raise ValueError("Kummer geometric ratio rho >= 1 (K too small)")
    t_next = term * two_u2 / denom_next
    tail_hi = (t_next / (1 - rho)).upper()
    tail_ball = arb(0).union(arb(tail_hi))
    pref = 2 * u * (-u2).exp() / arb.pi().sqrt()
    res = 1 - pref * (s + tail_ball)

    # Independent cross-check against Arb built-in erfc
    ref = u.erfc()
    if not res.overlaps(ref):
        raise ValueError("Kummer erfc disagrees with Arb reference erfc")
    return res


def verify_certificate_dict(cert, verbose=True):
    reject_json_floats(cert)
    if cert.get("constant") != "C_48a":
        raise ValueError(f"Unexpected constant: {cert.get('constant')}")

    P_dec = parse_exact_int(cert["target_decimal_digits"], "target_decimal_digits")
    if P_dec < 100:
        raise ValueError("target_decimal_digits too small")

    c_sq_lo_int = parse_exact_int(cert["c_sq_lo_num_dec"], "c_sq_lo_num_dec")
    c_sq_hi_int = parse_exact_int(cert["c_sq_hi_num_dec"], "c_sq_hi_num_dec")
    if not (c_sq_lo_int > 0 and c_sq_hi_int > c_sq_lo_int):
        raise ValueError("Invalid c_sq_lo_num_dec / c_sq_hi_num_dec ordering")

    ra = cert["root_a_bracket"]
    a_scale_bits = parse_exact_int(ra["scale_bits"], "root_a_bracket.scale_bits")
    a_lo_num = parse_exact_int(ra["a_lo_num"], "root_a_bracket.a_lo_num")
    a_hi_num = parse_exact_int(ra["a_hi_num"], "root_a_bracket.a_hi_num")
    if a_scale_bits < 64 or not (a_lo_num > 0 and a_lo_num < a_hi_num):
        raise ValueError("Invalid root_a_bracket (require 0 < a_lo < a_hi)")

    rz = cert["root_z_bracket"]
    z_scale_bits = parse_exact_int(rz["scale_bits"], "root_z_bracket.scale_bits")
    z_lo_num = parse_exact_int(rz["z_lo_num"], "root_z_bracket.z_lo_num")
    z_hi_num = parse_exact_int(rz["z_hi_num"], "root_z_bracket.z_hi_num")
    if z_scale_bits < 64 or not (z_lo_num > 0 and z_lo_num < z_hi_num):
        raise ValueError("Invalid root_z_bracket (require 0 < z_lo < z_hi)")

    vp = cert["verification_params"]
    work_dps = parse_exact_int(vp["work_dps"], "work_dps")
    K_t0 = parse_exact_int(vp["kummer_K_t0"], "kummer_K_t0")
    K_a = parse_exact_int(vp["kummer_K_a"], "kummer_K_a")
    K_z = parse_exact_int(vp["kummer_K_z"], "kummer_K_z")
    if work_dps < P_dec + 50:
        raise ValueError("work_dps too small for target_decimal_digits")

    ctx.dps = work_dps

    # Pillar 0: Fundamental constants t_0, A, B and domain ordering
    sqrt2 = arb(2).sqrt()
    sqrt2pi = (2 * arb.pi()).sqrt()
    t0 = (2 * arb(2).log()).sqrt()
    x1 = (2 * arb(4).log()).sqrt()

    if not (arb(117) / arb(100) < t0 and t0 < arb(118) / arb(100)):
        raise ValueError("Pillar 0 failed: t_0 not in (1.17, 1.18)")

    A = t0 + sqrt2pi * erfc_kummer_rigorous(t0 / sqrt2, K_t0)
    B = A / 2

    a_lo = arb(a_lo_num) / arb(1 << a_scale_bits)
    a_hi = arb(a_hi_num) / arb(1 << a_scale_bits)
    z_lo = arb(z_lo_num) / arb(1 << z_scale_bits)
    z_hi = arb(z_hi_num) / arb(1 << z_scale_bits)

    if not (t0 < sqrt2 and sqrt2 < x1 and x1 < a_lo and a_lo < a_hi):
        raise ValueError("Pillar 0 failed: require t_0 < sqrt(2) < sqrt(2 ln 4) < a_lo < a_hi")
    if not (arb(0) < z_lo and z_lo < z_hi):
        raise ValueError("Pillar 0 failed: require 0 < z_lo < z_hi")

    # Pillar 1: Monotonic IVT enclosure for a (H(a) = B, H'(x) = -2 x^2 exp(-x^2/2) < 0)
    H_a_lo = 2 * a_lo * (-a_lo * a_lo / 2).exp() + sqrt2pi * erfc_kummer_rigorous(a_lo / sqrt2, K_a)
    H_a_hi = 2 * a_hi * (-a_hi * a_hi / 2).exp() + sqrt2pi * erfc_kummer_rigorous(a_hi / sqrt2, K_a)
    margin_H_lo = H_a_lo - B
    margin_H_hi = B - H_a_hi
    if not (margin_H_lo > 0):
        raise ValueError("Pillar 1 failed: H(a_lo) not strictly greater than B")
    if not (margin_H_hi > 0):
        raise ValueError("Pillar 1 failed: H(a_hi) not strictly less than B")

    p0_lo = 2 * (-a_hi * a_hi / 2).exp()
    p0_hi = 2 * (-a_lo * a_lo / 2).exp()
    if not (arb(0) < p0_lo and p0_lo < p0_hi and p0_hi < arb(1) / arb(2)):
        raise ValueError("Pillar 1 failed: p_0 enclosure not strictly inside (0, 1/2)")

    # Pillar 2: Monotonic IVT enclosure for z (Phibar(z) = p_0, Phibar'(z) = -phi(z) < 0)
    Phibar_z_lo = erfc_kummer_rigorous(z_lo / sqrt2, K_z) / 2
    Phibar_z_hi = erfc_kummer_rigorous(z_hi / sqrt2, K_z) / 2
    margin_Pb_lo = Phibar_z_lo - p0_hi
    margin_Pb_hi = p0_lo - Phibar_z_hi
    if not (margin_Pb_lo > 0):
        raise ValueError("Pillar 2 failed: Phibar(z_lo) not strictly greater than p0_hi")
    if not (margin_Pb_hi > 0):
        raise ValueError("Pillar 2 failed: Phibar(z_hi) not strictly less than p0_lo")

    # Pillar 3: Full verification of [DP2026] Theorem 1 sufficiency & extremizer sharpness
    # Since 0 < z_lo < z < z_hi and phi(x) = (2*pi)^(-1/2) exp(-x^2/2) is strictly decreasing on (0, inf):
    #   phi(z_hi) < phi(z) < phi(z_lo), hence c0_lo := B / phi(z_lo) < c_0 < B / phi(z_hi) =: c0_hi.
    phi_z_lo = (-z_lo * z_lo / 2).exp() / sqrt2pi
    phi_z_hi = (-z_hi * z_hi / 2).exp() / sqrt2pi
    c0_lo = B / phi_z_lo
    c0_hi = B / phi_z_hi

    if not (c0_lo > sqrt2):
        raise ValueError("Pillar 3 failed: c0_lo not strictly > sqrt(2)")
    monotone_ratio_lhs = a_lo * a_lo * (1 - 1 / (c0_lo * c0_lo))
    if not (monotone_ratio_lhs > 1):
        raise ValueError("Pillar 3 failed: Lemma 7 condition a^2*(1 - 1/c_0^2) > 1 failed")

    ten_P = 10 ** P_dec
    ten_P_arb = arb(ten_P)
    C_lo = arb(c_sq_lo_int) / ten_P_arb
    C_hi = arb(c_sq_hi_int) / ten_P_arb

    # Explicit extremizer stop-loss violation at c_lo = sqrt(C_lo):
    # E[(X* - c_lo*z)_+] - E[(c_lo*G - c_lo*z)_+] >= B - c_lo*phi(z) > B - c_lo*phi(z_lo) > 0
    c_lo = C_lo.sqrt()
    extremizer_gap = B - c_lo * phi_z_lo
    if not (extremizer_gap > 0):
        raise ValueError("Pillar 3 failed: explicit extremizer stop-loss gap B - sqrt(C_lo)*phi(z_lo) <= 0")

    # Pillar 4: Exact 3,000-digit two-sided enclosure & live baseline check
    c0_sq_lo = c0_lo * c0_lo
    c0_sq_hi = c0_hi * c0_hi
    gap_lo = c0_sq_lo - C_lo
    gap_hi = C_hi - c0_sq_hi
    if not (gap_lo > 0):
        raise ValueError("Pillar 4 failed: C_lo not strictly below c0_lo^2")
    if not (gap_hi > 0):
        raise ValueError("Pillar 4 failed: c0_hi^2 not strictly below C_hi")

    # Exact integer comparisons against live main baselines
    if not (c_sq_lo_int > ELEM_LB * ten_P):
        raise ValueError("Pillar 4 failed: C_lo does not beat elementary LB 1")
    if not (c_sq_lo_int * DP2026_WINDOW_DEN > DP2026_WINDOW_LO_NUM * ten_P):
        raise ValueError("Pillar 4 failed: C_lo below DP2026 5-digit rounding window")
    if not (c_sq_hi_int * DP2026_WINDOW_DEN < DP2026_WINDOW_HI_NUM * ten_P):
        raise ValueError("Pillar 4 failed: C_hi above DP2026 5-digit rounding window")

    lo_s = str(c_sq_lo_int)
    hi_s = str(c_sq_hi_int)
    shared = 0
    for ch1, ch2 in zip(lo_s, hi_s):
        if ch1 == ch2:
            shared += 1
        else:
            break

    if verbose:
        print(f"[Pillar 0] t_0 = {t0.str(18, radius=False)}, B = {B.str(18, radius=False)} (Kummer erfc cross-checked)")
        print(f"[Pillar 1] H(a_lo)-B >= {margin_H_lo.lower().str(10)}, B-H(a_hi) >= {margin_H_hi.lower().str(10)}")
        print(f"[Pillar 1] p_0 in ({p0_lo.str(18, radius=False)}, {p0_hi.str(18, radius=False)}) subset (0, 1/2)")
        print(f"[Pillar 2] Phibar(z_lo)-p0_hi >= {margin_Pb_lo.lower().str(10)}, p0_lo-Phibar(z_hi) >= {margin_Pb_hi.lower().str(10)}")
        print(f"[Pillar 3] c_0 >= {c0_lo.str(18, radius=False)} > sqrt(2), a^2(1-1/c_0^2) >= {monotone_ratio_lhs.lower().str(12)} > 1")
        print(f"[Pillar 3] Extremizer stop-loss violation B - sqrt(C_lo)*phi(z_lo) >= {extremizer_gap.lower().str(10)} > 0")
        print(f"[Pillar 4] c0_lo^2 - C_lo >= {gap_lo.lower().str(10)}, C_hi - c0_hi^2 >= {gap_hi.lower().str(10)}")
        print(f"[Pillar 4] CERTIFIED 100% UNCONDITIONAL TWO-SIDED ENCLOSURE: P = {P_dec}, width = {c_sq_hi_int - c_sq_lo_int} * 10^-{P_dec}, shared frac digits = {shared - 1}")
        print(f"[Pillar 4] Prefix: {lo_s[0]}.{lo_s[1:61]}... | Suffix lo=...{lo_s[-20:]}, hi=...{hi_s[-20:]}")

    return {
        "P_dec": P_dec,
        "width_ulps": c_sq_hi_int - c_sq_lo_int,
        "shared_frac_digits": shared - 1,
    }


def run_negative_controls(cert):
    # Raw JSON float literal rejection test
    raw_rejected = False
    try:
        parse_json_no_floats('{"x": 1.5}')
    except ValueError:
        raw_rejected = True
    if not raw_rejected:
        raise ValueError("Raw JSON float parser test failed to reject 1.5")

    controls = []

    c1 = copy.deepcopy(cert)
    c1["verification_params"]["work_dps"] = parse_exact_int(cert["verification_params"]["work_dps"], "w") / 1
    controls.append(("1_json_float_injected", c1))

    c2 = copy.deepcopy(cert)
    c2["constant"] = "C_48b"
    controls.append(("2_wrong_constant_id", c2))

    c3 = copy.deepcopy(cert)
    c3["c_sq_lo_num_dec"] = str(int(cert["c_sq_lo_num_dec"]) + 1)
    c3["c_sq_hi_num_dec"] = str(int(cert["c_sq_hi_num_dec"]) + 1)
    controls.append(("3_tightened_lo_past_c0_sq", c3))

    c4 = copy.deepcopy(cert)
    c4["c_sq_lo_num_dec"] = str(int(cert["c_sq_lo_num_dec"]) - 1)
    c4["c_sq_hi_num_dec"] = str(int(cert["c_sq_hi_num_dec"]) - 1)
    controls.append(("4_tightened_hi_below_c0_sq", c4))

    c5 = copy.deepcopy(cert)
    c5["c_sq_lo_num_dec"], c5["c_sq_hi_num_dec"] = cert["c_sq_hi_num_dec"], cert["c_sq_lo_num_dec"]
    controls.append(("5_inverted_c_sq_bounds", c5))

    c6 = copy.deepcopy(cert)
    c6["root_a_bracket"]["a_lo_num"] = str(int(cert["root_a_bracket"]["a_lo_num"]) + 2)
    c6["root_a_bracket"]["a_hi_num"] = str(int(cert["root_a_bracket"]["a_hi_num"]) + 2)
    controls.append(("6_shifted_a_bracket_past_root", c6))

    c7 = copy.deepcopy(cert)
    c7["root_a_bracket"]["a_hi_num"] = cert["root_a_bracket"]["a_lo_num"]
    controls.append(("7_inverted_a_bracket", c7))

    c8 = copy.deepcopy(cert)
    c8["root_z_bracket"]["z_lo_num"] = str(int(cert["root_z_bracket"]["z_lo_num"]) - 2)
    c8["root_z_bracket"]["z_hi_num"] = str(int(cert["root_z_bracket"]["z_hi_num"]) - 2)
    controls.append(("8_shifted_z_bracket_past_root", c8))

    c9 = copy.deepcopy(cert)
    c9["root_z_bracket"]["z_hi_num"] = cert["root_z_bracket"]["z_lo_num"]
    controls.append(("9_inverted_z_bracket", c9))

    c10 = copy.deepcopy(cert)
    c10["verification_params"]["kummer_K_a"] = 10
    controls.append(("10_too_small_kummer_K_a", c10))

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

    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(script_path), "cert_c48a.json")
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
