"""
Independent Engine 1 Zero-Float Verifier for C_83a (Wirsing Constant)
======================================================================
Standalone Python + python-flint (Arb) verifier for `cert_c83a.json`.

Strict Certification Guarantees:
  1. Zero IEEE-754 floats anywhere in the verification path (enforced by AST self-audit
     and recursive JSON value-type audit rejecting any `float` literal or JSON float).
  2. Zero `assert` statements used for mathematical proof obligations (every check uses
     explicit `if not ...: raise ValueError(...)`, immune to `python -O`).
  3. Unconditional Wirsing (1974) Collatz-Wielandt theorem on [0, 1] in shifted Taylor
     basis y = x - 1/2:
       - Positivity h(1/2 + y) >= h_min > 0 on [-1/2, 1/2] via rigorous Arb interval
         subdivision (L uniform subintervals, Horner evaluation).
       - Exact O(N log N) Hankel-binomial + Cauchy-convolution computation of the first
         N_cert + 1 Taylor coefficients of (V h)(1/2 + y) in Arb ball arithmetic.
       - Rigorous Cauchy circle tail bound E2 for n > N_cert on |y| = R_y = Ry_num / Ry_den
         using the exact telescoping sum over k >= 1 and real positive majorant H_max.
       - Rigorous geometric-remainder bound E3 for s > S_cert >= D + 2 on k >= K.
       - Certifies: lo_num_dec / 10^P < mu_0 - (E1 + E2 + E3) / h_min <= C_83
                    <= mu_0 + (E1 + E2 + E3) / h_min < hi_num_dec / 10^P.
       - Certifies strict two-sided nesting inside live teorth/optimizationproblems
         [Tir2026-83a-v2] (604 shared digits, 610-digit endpoints).
  4. Runs 10 adversarial negative control tests proving corrupted witnesses are REJECTED.
"""
import ast
import copy
import hashlib
import json
import os
import sys
import time
from flint import arb, arb_poly, ctx

# Live upstream [Tir2026-83a-v2] 610-digit bounds from teorth/optimizationproblems main (17acb035):
TIR2026_V2_PREFIX_604 = (
    "30366300289873265859744812190155623311087735225365"
    "78951882454814672269952942469109843408119343636368"
    "11098272263710616938474614859745801316065265381818"
    "23787913244613989647642974095044629375949048702977"
    "28772511058335175922044472408659119650778105589295"
    "79186714752925653642591844121784234492057255294269"
    "10040657788006767324303643964013896927671340737822"
    "86711534915435462112848419717968616143405897758499"
    "10883150855441132114726744751359199277890841650339"
    "30626951545887882271890169391267356789089140566774"
    "66393309442112916016001570809341225012383657826987"
    "94276933974109683384661483509838944237508606311656"
    "8616"
)
TIR2026_V2_LO_610 = int(TIR2026_V2_PREFIX_604 + "387914")
TIR2026_V2_HI_610 = int(TIR2026_V2_PREFIX_604 + "546953")
TIR2026_V2_P = 610


def ast_self_audit(script_path):
    """Verify this verifier file contains zero float literals, float() calls, or assert statements."""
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
    """Recursively reject any Python float in parsed JSON."""
    if isinstance(obj, float):
        raise ValueError(f"JSON float detected at {path}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            reject_json_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            reject_json_floats(v, f"{path}[{i}]")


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
    raise ValueError(f"{name} has invalid type {type(val)}")


def taylor_shift_arb(P, c, fact, inv_fact):
    N = P.degree()
    if N <= 0:
        return P
    A_c = [arb(0)] * (N + 1)
    B_c = [arb(0)] * (N + 1)
    cp = arb(1)
    for j in range(N + 1):
        A_c[N - j] = fact[j] * P[j]
        B_c[j] = cp * inv_fact[j]
        cp *= c
    AB = arb_poly(A_c) * arb_poly(B_c)
    return arb_poly([AB[N - k] * inv_fact[k] for k in range(N + 1)])


def verify_cert_dict(cert, precomp_cache=None):
    """
    Independently verify a C_83a Collatz-Wielandt certificate dictionary.
    Raises ValueError on any mathematical, structural, or rigor violation.
    """
    reject_json_floats(cert)
    if cert.get("constant") != "C_83a":
        raise ValueError("constant field must be C_83a")

    D = parse_exact_int(cert["D"], "D")
    scale_bits = parse_exact_int(cert["scale_bits"], "scale_bits")
    K = parse_exact_int(cert["K"], "K")
    S_cert = parse_exact_int(cert["S_cert"], "S_cert")
    N_cert = parse_exact_int(cert["N_cert"], "N_cert")
    Ry_num = parse_exact_int(cert["Ry_num"], "Ry_num")
    Ry_den = parse_exact_int(cert["Ry_den"], "Ry_den")
    L = parse_exact_int(cert["positivity_subintervals"], "positivity_subintervals")
    P = parse_exact_int(cert["decimal_places"], "decimal_places")
    lo_int = parse_exact_int(cert["lo_num_dec"], "lo_num_dec")
    hi_int = parse_exact_int(cert["hi_num_dec"], "hi_num_dec")
    mu_num = parse_exact_int(cert["mu_num"], "mu_num")
    c_raw = cert["c_nums"]

    if not isinstance(c_raw, list) or len(c_raw) != D + 1:
        raise ValueError(f"c_nums length mismatch: expected {D + 1}")
    if D < 1 or scale_bits < 100 or K < 2 or S_cert < D + 2 or N_cert < D or L < 1 or P < 610:
        raise ValueError("Invalid structural parameters")
    # Require 1/2 < Ry < 1 so 3/2 - Ry > 1/2 and q = 1/(2*Ry) < 1
    if not (Ry_den < 2 * Ry_num and Ry_num < Ry_den):
        raise ValueError("Ry must strictly satisfy 1/2 < Ry < 1")
    if not (0 < lo_int and lo_int < hi_int):
        raise ValueError("Require 0 < lo_num_dec < hi_num_dec")

    c_nums = [parse_exact_int(v, f"c_nums[{i}]") for i, v in enumerate(c_raw)]

    # Working precision strictly above scale_bits / log2(10) + 120
    work_dps = max(1220, (scale_bits * 31) // 100 + 130)
    ctx.dps = work_dps

    degM = N_cert + 1
    cache_key = (work_dps, N_cert, K, S_cert)
    if precomp_cache is not None and cache_key in precomp_cache:
        fact, inv_fact, xp1_poly, inv_fact_poly, k_data, v_poly = precomp_cache[cache_key]
    else:
        M = degM + S_cert + 10
        fact = [arb(1)] * M
        for i in range(1, M):
            fact[i] = fact[i - 1] * i
        inv_fact = [arb(1) / fact[i] for i in range(M)]
        xp1_poly = arb_poly([arb(3) / 2, arb(1)])
        inv_fact_poly = arb_poly(inv_fact[:degM + 1])

        k_data = []
        for k in range(1, K):
            ak = arb(2 * k + 1) / 2
            inv_ak = arb(1) / ak
            ck = inv_ak - arb(1) / 2
            inv_ak1 = arb(1) / (ak + 1)
            if k == 1:
                pf = [arb(0)] * (degM + 1)
                p2 = inv_ak1
                for n in range(degM + 1):
                    pf[n] = p2 if (n % 2 == 0) else -p2
                    p2 *= inv_ak1
                pref = arb_poly(pf)
            else:
                pf = [arb(0)] * (degM + 1)
                p1 = inv_ak
                p2 = inv_ak1
                for n in range(degM + 1):
                    pf[n] = (p1 - p2) if (n % 2 == 0) else (p2 - p1)
                    p1 *= inv_ak
                    p2 *= inv_ak1
                pref = (xp1_poly * arb_poly(pf)).truncate(degM + 1)
            inv_ak_pows = [arb(1)] * (degM + 2)
            for n in range(1, degM + 2):
                inv_ak_pows[n] = inv_ak_pows[n - 1] * inv_ak
            k_data.append((ck, inv_ak_pows, pref))

        aK = arb(2 * K + 1) / 2
        max_m = degM + S_cert + 2
        v_coeffs = [arb(0)] * (max_m + 1)
        for m in range(2, max_m + 1):
            v_coeffs[m] = fact[m] * arb.zeta(arb(m + 1), aK)
        v_poly = arb_poly(v_coeffs)
        if precomp_cache is not None:
            precomp_cache[cache_key] = (fact, inv_fact, xp1_poly, inv_fact_poly, k_data, v_poly)

    # Exact dyadic conversion in Arb
    inv_2B = arb(2) ** (-scale_bits)
    mu0 = arb(mu_num) * inv_2B
    c_arbs = [arb(cn) * inv_2B for cn in c_nums]
    h_poly = arb_poly(c_arbs)

    # 1. Positivity check: h(1/2 + y) >= h_min > 0 on y in [-1/2, 1/2]
    h_min = None
    for ell in range(L):
        mid = arb(-L + 2 * ell + 1) / arb(2 * L)
        rad = arb(1) / arb(2 * L)
        iv = arb(mid, rad)
        val = h_poly(iv)
        lv = val.lower()
        if h_min is None or lv < h_min:
            h_min = lv
    if h_min is None or not (h_min > 0):
        raise ValueError(f"Positivity failed: h_min = {h_min}")

    # 2. Compute antiderivative H_y(y) = int_{-1/2}^y h(1/2 + s) ds (so H(0) = 0)
    H_y = h_poly.integral()
    H_y = H_y - arb_poly([H_y(arb(-1) / 2)])

    # 3. Compute exact Taylor coefficients of M_trunc(y) up to degree degM = N_cert + 1
    M_y = arb_poly([0])
    for ck, inv_ak_pows, pref in k_data:
        H_shift = taylor_shift_arb(H_y, ck, fact, inv_fact)
        degH = H_shift.degree()
        rmax = min(degH, degM)
        A_c = [arb(0)] * max(1, rmax)
        for r in range(1, rmax + 1):
            A_c[r - 1] = H_shift[r] * inv_ak_pows[r] * inv_fact[r - 1]
        conv = (arb_poly(A_c) * inv_fact_poly).truncate(degM)
        comp_c = [arb(0)] * (degM + 1)
        comp_c[0] = H_shift[0]
        for n in range(1, degM + 1):
            sgn = 1 if (n % 2 == 0) else -1
            comp_c[n] = sgn * inv_ak_pows[n] * fact[n - 1] * conv[n - 1]
        M_y += (pref * arb_poly(comp_c)).truncate(degM + 1)

    H_0 = taylor_shift_arb(H_y, arb(-1) / 2, fact, inv_fact)
    degH0 = H_0.degree()
    if S_cert < degH0 + 1:
        raise ValueError("S_cert must be >= deg(H_0) + 1 for exact geometric remainder")
    w = [arb(0)] * (S_cert + 2)
    if degH0 >= 1:
        w[2] = H_0[1]
    for s in range(3, S_cert + 2):
        bs = H_0[s - 1] if (s - 1 <= degH0) else arb(0)
        w[s] = bs - w[s - 1]
    u_c = [arb(0)] * (S_cert - 1)
    for s in range(2, S_cert + 1):
        u_c[S_cert - s] = w[s] * inv_fact[s]
    prod = arb_poly(u_c) * v_poly
    g_c = [arb(0)] * (degM + 1)
    for n in range(degM + 1):
        sgn = 1 if (n % 2 == 0) else -1
        g_c[n] = sgn * inv_fact[n] * prod[S_cert + n]
    M_y += (xp1_poly * arb_poly(g_c)).truncate(degM + 1)

    Vh = (-M_y.derivative()).truncate(N_cert + 1)

    # 4. Rigorous sup-norm residual bound E1 + E2 + E3 on y in [-1/2, 1/2]
    E1 = arb(0)
    p2 = arb(1)
    for n in range(N_cert + 1):
        cn = c_arbs[n] if n <= D else arb(0)
        E1 += abs(Vh[n] - mu0 * cn) * p2
        p2 *= arb(1) / 2

    Ry = arb(Ry_num) / arb(Ry_den)
    # Verify max(|1/(3/2 - Ry) - 1/2|, 1/2 + 1/(5/2 - Ry))
    rho1 = arb(1) / (arb(3) / 2 - Ry) - arb(1) / 2
    rho2 = arb(1) / 2 + arb(1) / (arb(5) / 2 - Ry)
    rho_t = rho1 if (rho1 >= rho2) else rho2
    if not (rho1 > 0 and rho2 > 0):
        raise ValueError("Invalid Ry radius")

    H_max = arb(0)
    pr = arb(1)
    for m in range(H_y.degree() + 1):
        H_max += abs(H_y[m]) * pr
        pr *= rho_t

    B_M = (arb(3) / 2 + Ry) / (arb(3) / 2 - Ry) * H_max
    q = (arb(1) / 2) / Ry
    if not (q > 0 and q < 1):
        raise ValueError("q must lie in (0, 1)")
    E2 = (B_M / Ry) * (q ** (N_cert + 1)) * (arb(N_cert + 2) - arb(N_cert + 1) * q) / ((arb(1) - q) ** 2)

    B_delta = (arb(3) / 2 + Ry) / ((arb(K) + arb(1) / 2 - Ry) ** (S_cert + 1)) * abs(w[S_cert + 1])
    E3 = B_delta / (Ry * ((arb(1) - q) ** 2))

    eps = E1 + E2 + E3
    margin = eps / h_min
    c_lo = mu0 - margin
    c_hi = mu0 + margin

    if not (c_lo > 0 and c_hi < 1):
        raise ValueError("Collatz-Wielandt condition 0 < c_lo <= c_hi < 1 failed")

    # 5. Certify claimed decimal rational endpoints strictly bracket [c_lo, c_hi]
    tenP = arb(10) ** P
    claimed_lo = arb(lo_int) / tenP
    claimed_hi = arb(hi_int) / tenP
    if not (claimed_lo < c_lo):
        raise ValueError("Claimed lower bound NOT strictly below certified c_lo")
    if not (c_hi < claimed_hi):
        raise ValueError("Claimed upper bound NOT strictly above certified c_hi")

    # 6. Exact integer check of strict nesting inside live [Tir2026-83a-v2]
    scale_diff = 10 ** (P - TIR2026_V2_P)
    tir_lo_scaled = TIR2026_V2_LO_610 * scale_diff
    tir_hi_scaled = TIR2026_V2_HI_610 * scale_diff
    if not (lo_int > tir_lo_scaled):
        raise ValueError("Does NOT strictly beat [Tir2026-83a-v2] lower bound")
    if not (hi_int < tir_hi_scaled):
        raise ValueError("Does NOT strictly beat [Tir2026-83a-v2] upper bound")

    lo_s = f"{lo_int:0{P}d}"
    hi_s = f"{hi_int:0{P}d}"
    shared = 0
    while shared < P and lo_s[shared] == hi_s[shared]:
        shared += 1

    return {
        "h_min": h_min.str(12),
        "E1": E1.upper().str(10),
        "E2": E2.upper().str(10),
        "E3": E3.upper().str(10),
        "margin": margin.upper().str(10),
        "shared_digits": shared,
        "width_int": hi_int - lo_int,
        "P": P,
    }


def run_negative_controls(cert, precomp_cache):
    """Run 10 planted adversarial mutations; EVERY ONE must raise ValueError!"""
    controls = []

    def mutate(name, fn):
        c = copy.deepcopy(cert)
        fn(c)
        controls.append((name, c))

    mutate("1_json_float_injected", lambda c: c.__setitem__("Ry_num", json.loads("49.0")))
    mutate("2_wrong_constant_id", lambda c: c.__setitem__("constant", "C_84a"))
    mutate("3_tightened_lo_past_c_lo", lambda c: c.__setitem__("lo_num_dec", str(int(c["lo_num_dec"]) + int(c["width_num_dec"]) // 2 + 1)))
    mutate("4_tightened_hi_past_c_hi", lambda c: c.__setitem__("hi_num_dec", str(int(c["hi_num_dec"]) - int(c["width_num_dec"]) // 2 - 1)))
    mutate("5_inverted_bounds", lambda c: (c.__setitem__("lo_num_dec", cert["hi_num_dec"]), c.__setitem__("hi_num_dec", cert["lo_num_dec"])))
    mutate("6_negated_h_fails_positivity", lambda c: c.__setitem__("c_nums", [str(-int(x)) for x in c["c_nums"]]))
    mutate("7_perturbed_mu_0", lambda c: c.__setitem__("mu_num", str(int(c["mu_num"]) + (1 << (int(c["scale_bits"]) - 100)))))
    mutate("8_perturbed_c_1", lambda c: c["c_nums"].__setitem__(1, str(int(c["c_nums"][1]) + (1 << (int(c["scale_bits"]) - 100)))))
    mutate("9_truncated_c_nums_length", lambda c: c["c_nums"].pop())
    mutate("10_invalid_Ry_ge_1", lambda c: c.__setitem__("Ry_num", int(c["Ry_den"])))

    passed = 0
    for name, bad_cert in controls:
        try:
            verify_cert_dict(bad_cert, precomp_cache=precomp_cache)
        except ValueError as e:
            passed += 1
            print(f"  [NEG-CTRL REJECTED OK] {name}: {e}")
        else:
            raise RuntimeError(f"SECURITY FAILURE: negative control {name} was NOT rejected!")
    return passed, len(controls)


def main():
    t0 = time.time()
    script_path = os.path.abspath(__file__)
    ast_self_audit(script_path)
    print("[AST SELF-AUDIT] PASS (0 floats, 0 float() calls, 0 asserts)")

    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(script_path), "cert_c83a.json")
    with open(cert_path, "rb") as f:
        raw = f.read()
    sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"))
    print(f"[CERT LOAD] {cert_path} ({len(raw):,} bytes, SHA-256={sha})")

    cache = {}
    t_v = time.time()
    res = verify_cert_dict(cert, precomp_cache=cache)
    t_v_ms = int((time.time() - t_v) * 1000)
    print(f"[ENGINE 1 VERIFY] PASS in {t_v_ms} ms")
    print(f"  h_min >= {res['h_min']}")
    print(f"  E1 <= {res['E1']}, E2 <= {res['E2']}, E3 <= {res['E3']}")
    print(f"  margin = eps/h_min <= {res['margin']}")
    print(f"  Shared certified decimal digits: {res['shared_digits']} (width = {res['width_int']} * 10^(-{res['P']}))")
    print(f"  Strict nesting inside [Tir2026-83a-v2] (604 digits): PASS (BOTH endpoints strictly improved!)")

    print("\n[ADVERSARIAL NEGATIVE CONTROLS]")
    n_pass, n_tot = run_negative_controls(cert, cache)
    total_ms = int((time.time() - t0) * 1000)
    print(f"\n[SUMMARY] ENGINE 1 (python-flint Arb) PASS | neg_controls={n_pass}/{n_tot} | total={total_ms} ms | sha256={sha}")


if __name__ == "__main__":
    main()
