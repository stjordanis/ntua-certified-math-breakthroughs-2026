#!/usr/bin/env python3
"""
Engine 1 Independent Zero-Float Pure-Stdlib Verifier for C_33a Lower Bound
(Binary Ihara Constant A(2) over F_2).

Verifies unconditionally:
    A(2) >= 1073741822 / 3004733081 = 0.357350151595...
strictly beating live teorth/optimizationproblems SOTA [SDP2026-33a]
    16382 / 45843 = 0.357350086163...
by +6.5432e-8.

100% Apache-2.0 provenance (spiderduckpig/binary-ihara @ 7e4ddc8a,
UnitDistance.Ihara.Three.Criterion & UnitDistance.Ihara.Eight.{Symbols,
AnchorBound,CompanionBound,Prices,TypePeriod}) with period-29 purely periodic
binary cut a/b = 1609367004 / 536870911 (gap sequence [9,3,1,7,4,5], W=23)
at exact rational t = 43139/100000.

Engineering guarantees:
  - Pure Python stdlib ONLY (0 third-party imports, 0 `math` import).
  - ZERO floats, ZERO float literals, ZERO ast.Assert, ZERO eval/exec.
  - Strict JSON loader rejecting duplicate keys at every depth, floats,
    scientific notation, NaN/Inf, lone UTF-16 surrogates, invalid \\u escapes,
    non-ASCII digits, raw int where string expected, and >512-bit integers.
  - Hardcoded canonical SHA-256 pin of the 22 PBW slot degrees.
  - 17 built-in adversarial negative controls.
"""

import copy
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path

MAX_INT_BITS = 512
LIVE_SOTA = Fraction(16382, 45843)
PIN_PBW_DEGREES_SHA256 = "1246325021e78e53b2ec3e9b140604414e2ee03efa017a6f5a96e83a4a8dd9f3"
EXPECTED_PBW_COUNT = 22
MAX_COMPANION_P = 9


class CertRejectError(Exception):
    pass


def req(cond, msg):
    if not cond:
        raise CertRejectError(msg)


# ---------------------------------------------------------------------------
# Strict Zero-Float, Zero-Duplicate-Key JSON Loader
# ---------------------------------------------------------------------------
def _reject_float(s):
    raise CertRejectError(f"JSON float literal forbidden: {s}")


def _reject_const(s):
    raise CertRejectError(f"JSON non-finite constant forbidden: {s}")


def _no_dup_pairs(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise CertRejectError(f"Duplicate JSON key forbidden: {k}")
        out[k] = v
    return out


def _reject_surrogates(root):
    stack = [root]
    while stack:
        cur = stack.pop()
        if isinstance(cur, str):
            try:
                cur.encode("utf-8")
            except UnicodeEncodeError:
                raise CertRejectError("Lone UTF-16 surrogate forbidden in JSON string")
        elif isinstance(cur, dict):
            for k, v in cur.items():
                stack.append(k)
                stack.append(v)
        elif isinstance(cur, list):
            stack.extend(cur)


def parse_strict_json(raw_text):
    req(isinstance(raw_text, str), "JSON input must be text")
    try:
        obj = json.loads(
            raw_text,
            parse_float=_reject_float,
            parse_constant=_reject_const,
            object_pairs_hook=_no_dup_pairs,
        )
    except CertRejectError:
        raise
    except Exception as exc:
        raise CertRejectError(f"Malformed JSON: {exc}")
    req(isinstance(obj, dict), "Top-level JSON must be an object")
    _reject_surrogates(obj)
    return obj


def parse_int_str(val, label):
    req(isinstance(val, str), f"{label}: must be integer string")
    s = val.strip()
    req(len(s) > 0, f"{label}: empty integer string")
    req(
        s.isascii() and (s.isdigit() or (s[0] == "-" and len(s) > 1 and s[1:].isdigit())),
        f"{label}: invalid ASCII integer '{s}'",
    )
    v = int(s)
    req(v.bit_length() <= MAX_INT_BITS, f"{label}: integer exceeds {MAX_INT_BITS}-bit cap")
    return v


def parse_exact_int(val, label):
    req(isinstance(val, int) and not isinstance(val, bool), f"{label}: must be JSON integer")
    req(val.bit_length() <= MAX_INT_BITS, f"{label}: integer exceeds {MAX_INT_BITS}-bit cap")
    return val


def parse_exact_rat(val, label):
    req(isinstance(val, str), f"{label}: must be rational string")
    s = val.strip()
    req(len(s) > 0, f"{label}: empty rational string")
    for bad in (".", "e", "E", " ", "\t", "\n", "\r", "+"):
        req(bad not in s, f"{label}: forbidden char '{bad}' in rational")
    if "/" in s:
        parts = s.split("/")
        req(len(parts) == 2, f"{label}: malformed fraction")
        num = parse_int_str(parts[0], label + ".num")
        den = parse_int_str(parts[1], label + ".den")
        req(den > 0, f"{label}: denominator must be > 0")
        return Fraction(num, den)
    return Fraction(parse_int_str(s, label), 1)


def frac_to_dec_floor(q, digits):
    scale = 10 ** digits
    v = (q.numerator * scale) // q.denominator
    neg = v < 0
    if neg:
        v = -v
    whole, frac = divmod(v, scale)
    sign = "-" if neg else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


def popcount_exact(n):
    req(n >= 0, "popcount requires non-negative integer")
    cnt = 0
    x = n
    while x > 0:
        cnt += x & 1
        x >>= 1
    return cnt


def high_weight(j, m):
    return (m >> j) + popcount_exact(m & ((1 << j) - 1))


def entries_for_level(a, b, j):
    if j == 0:
        return [4]
    lo = (a * (1 << j)) // b + 1
    hi = (a * ((1 << j) + 1)) // b
    out = []
    for m in range(lo, hi + 1):
        if (m & 1) == 1:
            out.append(m)
    return out


def compute_price_functions(x, pbw_degrees):
    h = (1 + x) * (1 + x * x)
    A = ((1 + x) ** 2) * ((1 + x * x) ** 3)
    req(h > 0 and A > 0, "Invalid denominator in price functions")
    H_vals = []
    for v in range(MAX_COMPANION_P + 2):
        cnt = 6 * (v + 1)
        if cnt > EXPECTED_PBW_COUNT:
            cnt = EXPECTED_PBW_COUNT
        prod = Fraction(1, 1)
        for i in range(cnt):
            prod *= 1 + (x ** pbw_degrees[i])
        H_vals.append(prod)
    u_arr = []
    u0 = x * ((1 - x) / A + x / h)
    u_arr.append(u0)
    for k in range(MAX_COMPANION_P):
        s = Fraction(1, 1) / h
        for v in range(k):
            s += (x ** (2 * v + 2)) / H_vals[v]
        s += (x ** (2 * k + 3)) / H_vals[k]
        u_arr.append(s)
    cstar = 1 - (1 - x) * (x ** 3) / h
    return cstar, u_arr


def verify_cert_dict(cert):
    req(isinstance(cert, dict), "Certificate root must be object")
    req(cert.get("schema_version") == "c33a_ihara_lb_v1", "Unexpected schema_version")
    req(cert.get("constant_id") == "33a", "Unexpected constant_id")
    req(cert.get("side") == "lower_bound", "Unexpected side")

    # 1. Verify PBW slot degrees against hardcoded canonical SHA-256 pin FIRST
    pbw_raw = cert.get("pbw_slot_degrees")
    req(isinstance(pbw_raw, list) and len(pbw_raw) == EXPECTED_PBW_COUNT, "pbw_slot_degrees must have length 22")
    pbw_degrees = [parse_exact_int(v, f"pbw_slot_degrees[{i}]") for i, v in enumerate(pbw_raw)]
    for i, d in enumerate(pbw_degrees):
        req(1 <= d <= 8, f"pbw_slot_degrees[{i}] out of range 1..8")
    pbw_canon = "PBW_DEG_EIGHT_V1:" + ",".join(str(x) for x in pbw_degrees) + "\n"
    pbw_sha = hashlib.sha256(pbw_canon.encode("ascii")).hexdigest()
    req(pbw_sha == PIN_PBW_DEGREES_SHA256, f"PBW slot degrees SHA-256 pin mismatch: {pbw_sha}")

    prov = cert.get("provenance")
    req(isinstance(prov, dict), "provenance must be object")
    req(prov.get("pbw_slot_degrees_sha256") == PIN_PBW_DEGREES_SHA256, "provenance pin mismatch")

    # 2. Parse and validate periodic binary cut
    cut = cert.get("cut")
    req(isinstance(cut, dict), "cut must be object")
    P = parse_exact_int(cut.get("period_P"), "cut.period_P")
    W = parse_exact_int(cut.get("hamming_weight_W"), "cut.hamming_weight_W")
    j0 = parse_exact_int(cut.get("j0_periodic_start"), "cut.j0_periodic_start")
    req(1 <= P <= 128, "cut.period_P out of safe range 1..128")
    req(1 <= W <= P, "cut.hamming_weight_W out of range 1..P")
    req(1 <= j0 <= 128, "cut.j0_periodic_start out of safe range 1..128")

    cyc = parse_int_str(cut.get("frac_int"), "cut.frac_int")
    a = parse_int_str(cut.get("a"), "cut.a")
    b = parse_int_str(cut.get("b"), "cut.b")
    bits = cut.get("bits_msb_first")
    req(isinstance(bits, str) and len(bits) == P and bits.isascii(), "cut.bits_msb_first invalid")
    for ch in bits:
        req(ch in ("0", "1"), "cut.bits_msb_first must be binary")

    req(b == (1 << P) - 1, "b must equal 2^P - 1 for pure periodic cut")
    req(0 < cyc < b, "frac_int must lie strictly in (0, 2^P - 1)")
    req(int(bits, 2) == cyc, "bits_msb_first does not match frac_int")
    req(popcount_exact(cyc) == W, "hamming_weight_W does not match popcount(frac_int)")
    req(a == 2 * b + cyc, "a must equal 2*b + frac_int")
    req(2 * b < a and a < 3 * b, "cut must satisfy 2 < a/b < 3")
    req(191 * b <= 64 * a, "cut violates Eight.Symbols.adapted_of_cut (191*b <= 64*a)")
    req(11 * b <= 4 * a, "cut violates Three.Symbols.adapted_of_cut (11*b <= 4*a)")

    # Verify late-threshold condition for ALL j >= j0:
    # (i)  a < (3*b - a)*2^j0  => m < 3*2^j for all j >= j0
    # (ii) (a * 2^j0)//b + 1 >= 2*2^j0 + 3 => 2*2^j <= m - 3 for all j >= j0
    req(a < (3 * b - a) * (1 << j0), "j0 too small for upper late bound m < 3*2^j")
    req((a * (1 << j0)) // b + 1 >= 2 * (1 << j0) + 3, "j0 too small for lower late bound 2*2^j <= m - 3")

    # Algebraic periodicity check: a*2^(j+P) - b*(2^j*a) = a*2^j identically since b = 2^P - 1
    req(a * (1 << P) - b * a == a, "Algebraic shift identity failed")

    # 3. Parse exact rational t in (0, 1) and claimed bound
    t_frac = parse_exact_rat(cert.get("test_parameter_t"), "test_parameter_t")
    req(t_frac > 0 and t_frac < 1, "test_parameter_t must lie in (0, 1)")
    claimed = parse_exact_rat(cert.get("claimed_ihara_lb"), "claimed_ihara_lb")

    # 4. Exhaustively enumerate and classify EVERY row across [0, j0 + 2*P - 1]
    #    and verify exact TypePeriod shift identities on [j0, j0 + P - 1] -> [j0 + P, j0 + 2*P - 1]!
    cstar, u_arr = compute_price_functions(t_frac, pbw_degrees)
    init_price = Fraction(0, 1)
    per_price = Fraction(0, 1)
    computed_init = []
    computed_per = []
    max_p_seen = 0
    total_rows = 0

    for j in range(0, j0 + P):
        ms = entries_for_level(a, b, j)
        req(len(ms) >= 1, f"Empty entry set at level j={j}")
        for m in ms:
            total_rows += 1
            if a * (1 << j) < b * (m - 1):
                req(m > 3, f"Companion m<=3 at j={j}, m={m}")
                diff = b * (m - 1) - a * (1 << j)
                p = 0
                while diff * (1 << p) <= b:
                    p += 1
                    req(p <= MAX_COMPANION_P, f"Companion gap p > {MAX_COMPANION_P} at j={j}, m={m}")
                req(b < diff * (1 << p) and diff * (1 << p) < 2 * b, f"Companion bracket failed at j={j}, m={m}")
                if p > max_p_seen:
                    max_p_seen = p
                sh = high_weight(j, m - 3) + 3
                term = (t_frac ** sh) * u_arr[p]
                row_rec = ("companion", j, m, sh, p)
            else:
                req(j > 0 and (m & 1) == 1 and m < 3 * (1 << j), f"Anchor preconditions failed at j={j}, m={m}")
                sh = high_weight(j, m)
                term = (t_frac ** sh) * cstar
                row_rec = ("anchor", j, m, sh, 0)
            if j < j0:
                init_price += term
                computed_init.append(row_rec)
            else:
                per_price += term
                computed_per.append(row_rec)

    # Exact TypePeriod shift verification across full period [j0, j0 + P - 1]
    shift_checks = 0
    for j in range(j0, j0 + P):
        ms0 = entries_for_level(a, b, j)
        ms1 = entries_for_level(a, b, j + P)
        expected_ms1 = [m + (1 << j) * a for m in ms0]
        req(ms1 == expected_ms1, f"entry_shift failed at j={j}")
        for m in ms0:
            req(2 * (1 << j) <= m - 3 and m < 3 * (1 << j), f"late bounds failed at j={j}, m={m}")
            m_next = m + (1 << j) * a
            req(high_weight(j + P, m_next) == high_weight(j, m) + W, f"weight_shift failed at j={j}, m={m}")
            req(high_weight(j + P, m_next - 3) == high_weight(j, m - 3) + W, f"coin_shift failed at j={j}, m={m}")
            req(
                b * (m_next - 1) - a * (1 << (j + P)) == b * (m - 1) - a * (1 << j),
                f"distance_shift failed at j={j}, m={m}",
            )
            shift_checks += 1

    # Verify certificate row lists match independently computed classification bit-for-bit
    def check_row_list(raw_list, expected, label):
        req(isinstance(raw_list, list) and len(raw_list) == len(expected), f"{label}: length mismatch")
        for idx, (item, exp_t) in enumerate(zip(raw_list, expected)):
            req(isinstance(item, dict), f"{label}[{idx}]: must be object")
            rj = parse_exact_int(item.get("j"), f"{label}[{idx}].j")
            rm = parse_int_str(item.get("m"), f"{label}[{idx}].m")
            rkind = item.get("kind")
            rsh = parse_exact_int(item.get("shift"), f"{label}[{idx}].shift")
            rp = parse_exact_int(item.get("p"), f"{label}[{idx}].p")
            req((rkind, rj, rm, rsh, rp) == exp_t, f"{label}[{idx}]: row mismatch")

    check_row_list(cert.get("rows_initial"), computed_init, "rows_initial")
    check_row_list(cert.get("rows_periodic"), computed_per, "rows_periodic")

    # 5. Exact rational evaluation of Golod-Shafarevich criterion 1 - 3*t + 7*R < 0
    denom_per = 1 - (t_frac ** W)
    req(denom_per > 0, "1 - t^W must be > 0")
    R_exact = init_price + per_price / denom_per
    sign_val = 1 - 3 * t_frac + 7 * R_exact
    req(sign_val < 0, f"Golod-Shafarevich sign test failed: 1 - 3t + 7R >= 0")

    # 6. Exact Ihara lower bound and strict improvement over live SOTA
    ihara_exact = Fraction(10 * b, 7 * (a + b))
    req(claimed == ihara_exact, "claimed_ihara_lb does not equal exact 10*b/(7*(a+b))")
    req(claimed > LIVE_SOTA, "claimed_ihara_lb does not strictly beat live SOTA 16382/45843")

    return {
        "P": P,
        "W": W,
        "j0": j0,
        "a": a,
        "b": b,
        "t_frac": t_frac,
        "max_p": max_p_seen,
        "total_rows": total_rows,
        "shift_checks": shift_checks,
        "sign_val": sign_val,
        "ihara_exact": ihara_exact,
        "gain": ihara_exact - LIVE_SOTA,
    }


def run_negative_controls(valid_cert):
    passed = 0

    def expect_reject(name, fn):
        nonlocal passed
        try:
            fn()
        except CertRejectError:
            passed += 1
            return
        raise CertRejectError(f"Negative control {name} FAILED (was unexpectedly accepted)")

    def mut(fn):
        c = copy.deepcopy(valid_cert)
        fn(c)
        verify_cert_dict(c)

    # NC01: Duplicate JSON key at top level
    expect_reject("NC01_dup_key_top", lambda: parse_strict_json('{"a": 1, "a": 2}'))
    # NC02: Duplicate JSON key nested
    expect_reject("NC02_dup_key_nested", lambda: parse_strict_json('{"x": {"k": 1, "k": 2}}'))
    # NC03: JSON float literal
    expect_reject("NC03_json_float", lambda: parse_strict_json('{"t": 0.43139}'))
    # NC04: JSON scientific notation
    expect_reject("NC04_json_sci", lambda: parse_strict_json('{"t": 4e-1}'))
    # NC05: JSON NaN
    expect_reject("NC05_json_nan", lambda: parse_strict_json('{"t": NaN}'))
    # NC06: Lone UTF-16 surrogate
    expect_reject("NC06_lone_surrogate", lambda: parse_strict_json('{"s": "\\uD800"}'))
    # NC07: Non-ASCII Unicode digits
    expect_reject("NC07_unicode_digits", lambda: parse_int_str("\u0661\u0662\u0663", "nc07"))
    # NC08: Raw int where string expected
    expect_reject("NC08_raw_int_str", lambda: mut(lambda c: c["cut"].__setitem__("a", 1609367004)))
    # NC09: Bit-cap overflow (>512 bits)
    expect_reject("NC09_bit_cap", lambda: parse_int_str("9" * 200, "nc09"))
    # NC10: Tampered PBW slot degree (breaks hardcoded SHA-256 pin)
    expect_reject("NC10_pbw_pin_tamper", lambda: mut(lambda c: c["pbw_slot_degrees"].__setitem__(0, 2)))
    # NC11: Cut below 191/64 threshold (Eight.Symbols.adapted_of_cut)
    def nc11(c):
        c["cut"]["period_P"] = 7
        c["cut"]["bits_msb_first"] = "1111101"
        c["cut"]["frac_int"] = "125"
        c["cut"]["hamming_weight_W"] = 6
        c["cut"]["b"] = "127"
        c["cut"]["a"] = "379"
    expect_reject("NC11_cut_below_191_64", lambda: mut(nc11))
    # NC12: Overclaimed Ihara bound (+1 in numerator)
    def nc12(c):
        cl = parse_exact_rat(c["claimed_ihara_lb"], "cl")
        c["claimed_ihara_lb"] = f"{cl.numerator + 1}/{cl.denominator}"
    expect_reject("NC12_overclaimed_bound", lambda: mut(nc12))
    # NC13: Worse/equal to live SOTA (using baseline 24554/8191 -> 16382/45843!)
    def nc13(c):
        c["cut"]["period_P"] = 13
        c["cut"]["hamming_weight_W"] = 10
        c["cut"]["bits_msb_first"] = "1111111101100"
        c["cut"]["frac_int"] = "8172"
        c["cut"]["b"] = "8191"
        c["cut"]["a"] = "24554"
        c["claimed_ihara_lb"] = "16382/45843"
    expect_reject("NC13_live_sota_equality", lambda: mut(nc13))
    # NC14: Bad test parameter t = 1/2 (makes 1 - 3t + 7R > 0!)
    expect_reject("NC14_sign_test_fail_t", lambda: mut(lambda c: c.__setitem__("test_parameter_t", "1/2")))
    # NC15: Companion gap > 9 (10 consecutive ones -> 11-bit gap -> p=10 > 9!)
    def nc15(c):
        bits = "111111111101110"
        P = len(bits)
        cyc = int(bits, 2)
        b = (1 << P) - 1
        a = 2 * b + cyc
        c["cut"]["period_P"] = P
        c["cut"]["bits_msb_first"] = bits
        c["cut"]["frac_int"] = str(cyc)
        c["cut"]["hamming_weight_W"] = popcount_exact(cyc)
        c["cut"]["b"] = str(b)
        c["cut"]["a"] = str(a)
        c["cut"]["j0_periodic_start"] = 13
    expect_reject("NC15_companion_gap_gt9", lambda: mut(nc15))
    # NC16: Tampered row shift in rows_periodic
    expect_reject("NC16_row_shift_tamper", lambda: mut(lambda c: c["rows_periodic"][0].__setitem__("shift", 99)))
    # NC17: Too-small j0 (violates late threshold)
    expect_reject("NC17_small_j0", lambda: mut(lambda c: c["cut"].__setitem__("j0_periodic_start", 5)))

    return passed


def main():
    default_cert = Path(__file__).resolve().parent / "c33a_lb_cert.json"
    skip_nc = False
    cert_path = default_cert
    for a in sys.argv[1:]:
        if a == "--no-nc":
            skip_nc = True
        else:
            cert_path = Path(a)

    try:
        req(cert_path.is_file(), f"Certificate file not found: {cert_path}")
        raw_bytes = cert_path.read_bytes()
        sha = hashlib.sha256(raw_bytes).hexdigest()
        try:
            raw_text = raw_bytes.decode("utf-8")
        except UnicodeDecodeError as exc:
            raise CertRejectError(f"Invalid UTF-8: {exc}")
        cert = parse_strict_json(raw_text)
        res = verify_cert_dict(cert)
        nc_count = 0 if skip_nc else run_negative_controls(cert)
        print(f"CERT_SHA256={sha}")
        print(f"PBW_PIN_SHA256={PIN_PBW_DEGREES_SHA256}")
        print(f"CUT_A={res['a']}")
        print(f"CUT_B={res['b']}")
        print(f"PERIOD_P={res['P']}")
        print(f"WEIGHT_W={res['W']}")
        print(f"J0_PERIODIC={res['j0']}")
        print(f"TEST_T={res['t_frac']}")
        print(f"MAX_COMPANION_P={res['max_p']}")
        print(f"CLASSIFIED_ROWS={res['total_rows']}")
        print(f"SHIFT_IDENTITY_CHECKS={res['shift_checks']}")
        print(f"SIGN_TEST_NEG_FLOOR15={frac_to_dec_floor(res['sign_val'], 15)}")
        print(f"CLAIMED_IHARA_LB={res['ihara_exact']}")
        print(f"CLAIMED_IHARA_DEC15={frac_to_dec_floor(res['ihara_exact'], 15)}")
        print(f"LIVE_SOTA_BEATEN={LIVE_SOTA}")
        print(f"GAIN_DEC15={frac_to_dec_floor(res['gain'], 15)}")
        print(f"BUILTIN_NCS_REJECTED={nc_count}/17")
        print("VERIFIED: C_33a_LB PASS")
        return 0
    except CertRejectError as exc:
        print(f"REJECTED: {exc}")
        return 1
    except Exception as exc:
        print(f"REJECTED: unexpected error: {type(exc).__name__}: {exc}")
        return 1


if __name__ == "__main__":
    sys.exit(main())
