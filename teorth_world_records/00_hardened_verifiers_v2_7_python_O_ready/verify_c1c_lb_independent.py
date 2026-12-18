#!/usr/bin/env python3
"""Independent zero-float verifier (Engine 1: pure Python 3 stdlib) for WR #77 (C_1c LB).

100% UNCONDITIONAL, 100% ORIGINAL lower bound for the Barnard-Steinerberger autocorrelation
constant C_1c, strictly improving [Sag2026]'s exact rational bound by > +4.0342e-32 via a
72-bit dyadic 1-spike degree-24 piecewise-polynomial test function f = s^{-1} 1_{[-s/2,s/2)} + h.
Verifies f >= 0 everywhere on R, exact total mass, exact Heaviside distributional autocorrelation
g(t) = (f * f~)(t) across all 73 lag breakpoints with end-of-support zero check, and exact
de Casteljau Bernstein certification g(t) >= T_cert on all 35 cells covering [0, 1].
Zero floats, zero external packages, zero assert statements.
"""
import copy
from fractions import Fraction
import hashlib
from pathlib import Path
import sys

MAX_JSON_DEPTH = 64
MAX_INT_DIGITS = 2000
MAX_RAT_LEN = 4096

PINNED_SOTA_REF_SHA256 = "364bbb265cb31f5aea90ce1a81118c86dcc6ffc8da93936a230fac32ddc7e64b"


class VerificationError(Exception):
    pass


def fail(msg: str) -> None:
    raise VerificationError(msg)


# ---------------------------------------------------------------------------
# Strict Zero-Float RFC-8259 JSON Parser
# ---------------------------------------------------------------------------
class StrictJsonParser:
    def __init__(self, text: str) -> None:
        self.s = text
        self.n = len(text)
        self.i = 0

    def skip_ws(self) -> None:
        while self.i < self.n and self.s[self.i] in (" ", "\t", "\r", "\n"):
            self.i += 1

    def parse(self):
        self.skip_ws()
        val = self.parse_value(0)
        self.skip_ws()
        if self.i != self.n:
            fail("JSON trailing data")
        return val

    def parse_value(self, depth: int):
        if depth > MAX_JSON_DEPTH:
            fail("JSON nesting depth exceeded")
        self.skip_ws()
        if self.i >= self.n:
            fail("JSON unexpected EOF")
        ch = self.s[self.i]
        if ch == "{":
            return self.parse_object(depth + 1)
        if ch == "[":
            return self.parse_array(depth + 1)
        if ch == '"':
            return self.parse_string()
        if ch == "t":
            if self.s[self.i : self.i + 4] == "true":
                self.i += 4
                return True
            fail("JSON invalid literal")
        if ch == "f":
            if self.s[self.i : self.i + 5] == "false":
                self.i += 5
                return False
            fail("JSON invalid literal")
        if ch == "n":
            if self.s[self.i : self.i + 4] == "null":
                self.i += 4
                return None
            fail("JSON invalid literal")
        if ch == "-" or ("0" <= ch <= "9"):
            return self.parse_integer()
        fail("JSON unexpected character")

    def parse_hex4(self) -> int:
        if self.i + 4 > self.n:
            fail("JSON truncated unicode escape")
        h = self.s[self.i : self.i + 4]
        val = 0
        for c in h:
            if "0" <= c <= "9":
                d = ord(c) - 48
            elif "a" <= c <= "f":
                d = ord(c) - 87
            elif "A" <= c <= "F":
                d = ord(c) - 55
            else:
                fail("JSON invalid hex digit")
            val = (val << 4) | d
        self.i += 4
        return val

    def parse_string(self) -> str:
        if self.i >= self.n or self.s[self.i] != '"':
            fail("JSON expected quote")
        self.i += 1
        out = []
        while self.i < self.n:
            c = self.s[self.i]
            self.i += 1
            if c == '"':
                return "".join(out)
            if ord(c) < 0x20:
                fail("JSON control character in string")
            if c == "\\":
                if self.i >= self.n:
                    fail("JSON truncated escape")
                esc = self.s[self.i]
                self.i += 1
                if esc == '"':
                    out.append('"')
                elif esc == "\\":
                    out.append("\\")
                elif esc == "/":
                    out.append("/")
                elif esc == "b":
                    out.append("\b")
                elif esc == "f":
                    out.append("\f")
                elif esc == "n":
                    out.append("\n")
                elif esc == "r":
                    out.append("\r")
                elif esc == "t":
                    out.append("\t")
                elif esc == "u":
                    code = self.parse_hex4()
                    if 0xD800 <= code <= 0xDBFF:
                        if self.i + 2 > self.n or self.s[self.i : self.i + 2] != "\\u":
                            fail("JSON lone high surrogate")
                        self.i += 2
                        low = self.parse_hex4()
                        if not (0xDC00 <= low <= 0xDFFF):
                            fail("JSON invalid low surrogate")
                        out.append(chr(0x10000 + ((code - 0xD800) << 10) + (low - 0xDC00)))
                    elif 0xDC00 <= code <= 0xDFFF:
                        fail("JSON lone low surrogate")
                    else:
                        out.append(chr(code))
                else:
                    fail("JSON invalid escape sequence")
            else:
                out.append(c)
        fail("JSON unterminated string")

    def parse_integer(self) -> int:
        start = self.i
        if self.s[self.i] == "-":
            self.i += 1
            if self.i >= self.n:
                fail("JSON trailing minus")
        if self.s[self.i] == "0":
            self.i += 1
            if self.i < self.n and "0" <= self.s[self.i] <= "9":
                fail("JSON leading zero")
        elif "1" <= self.s[self.i] <= "9":
            while self.i < self.n and "0" <= self.s[self.i] <= "9":
                self.i += 1
        else:
            fail("JSON invalid integer")
        if self.i < self.n and self.s[self.i] in (".", "e", "E"):
            fail("JSON floats and scientific notation are strictly forbidden")
        tok = self.s[start : self.i]
        digits = tok[1:] if tok.startswith("-") else tok
        if len(digits) > MAX_INT_DIGITS:
            fail("JSON integer exceeds digit cap")
        if not (digits.isascii() and digits.isdigit()):
            fail("JSON non-ASCII digits forbidden")
        return int(tok)

    def parse_array(self, depth: int):
        self.i += 1
        self.skip_ws()
        arr = []
        if self.i < self.n and self.s[self.i] == "]":
            self.i += 1
            return arr
        while True:
            arr.append(self.parse_value(depth))
            self.skip_ws()
            if self.i >= self.n:
                fail("JSON unterminated array")
            c = self.s[self.i]
            if c == "]":
                self.i += 1
                return arr
            if c == ",":
                self.i += 1
                continue
            fail("JSON expected ',' or ']'")

    def parse_object(self, depth: int):
        self.i += 1
        self.skip_ws()
        obj = {}
        if self.i < self.n and self.s[self.i] == "}":
            self.i += 1
            return obj
        while True:
            self.skip_ws()
            if self.i >= self.n or self.s[self.i] != '"':
                fail("JSON expected key string")
            key = self.parse_string()
            if key in obj:
                fail(f"JSON duplicate key {key}")
            self.skip_ws()
            if self.i >= self.n or self.s[self.i] != ":":
                fail("JSON expected ':'")
            self.i += 1
            obj[key] = self.parse_value(depth)
            self.skip_ws()
            if self.i >= self.n:
                fail("JSON unterminated object")
            c = self.s[self.i]
            if c == "}":
                self.i += 1
                return obj
            if c == ",":
                self.i += 1
                continue
            fail("JSON expected ',' or '}'")


def strict_json_loads(text: str):
    return StrictJsonParser(text).parse()


def canonical_json_str(obj) -> str:
    if isinstance(obj, dict):
        return "{" + ",".join(canonical_json_str(k) + ":" + canonical_json_str(obj[k]) for k in sorted(obj.keys())) + "}"
    if isinstance(obj, list):
        return "[" + ",".join(canonical_json_str(x) for x in obj) + "]"
    if isinstance(obj, str):
        out = ['"']
        for ch in obj:
            o = ord(ch)
            if ch == '"':
                out.append('\\"')
            elif ch == "\\":
                out.append("\\\\")
            elif ch == "\b":
                out.append("\\b")
            elif ch == "\f":
                out.append("\\f")
            elif ch == "\n":
                out.append("\\n")
            elif ch == "\r":
                out.append("\\r")
            elif ch == "\t":
                out.append("\\t")
            elif o < 0x20:
                out.append(f"\\u{o:04x}")
            else:
                out.append(ch)
        out.append('"')
        return "".join(out)
    if isinstance(obj, bool):
        return "true" if obj else "false"
    if obj is None:
        return "null"
    if isinstance(obj, int):
        return str(obj)
    fail("Unsupported type in canonical JSON")


def parse_bounded_int(val, lo: int, hi: int, label: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        fail(f"{label}: expected raw JSON integer")
    if val < lo or val > hi:
        fail(f"{label}: integer out of bounds")
    return val


def parse_strict_uint_str(s: str, label: str, allow_zero: bool) -> int:
    if len(s) == 0 or len(s) > MAX_INT_DIGITS:
        fail(f"{label}: invalid digit length")
    if not (s.isascii() and s.isdigit()):
        fail(f"{label}: non-ASCII or non-digit characters")
    if len(s) > 1 and s[0] == "0":
        fail(f"{label}: leading zero forbidden")
    v = int(s)
    if not allow_zero and v == 0:
        fail(f"{label}: zero forbidden")
    return v


def parse_signed_int_str(val, label: str) -> int:
    if not isinstance(val, str):
        fail(f"{label}: expected integer string")
    if len(val) == 0 or len(val) > MAX_INT_DIGITS + 1:
        fail(f"{label}: string length out of bounds")
    s = val
    neg = False
    if s.startswith("-"):
        neg = True
        s = s[1:]
        if s == "0":
            fail(f"{label}: negative zero forbidden")
    v = parse_strict_uint_str(s, label, allow_zero=True)
    return -v if neg else v


def parse_rat(val, label: str) -> Fraction:
    if not isinstance(val, str):
        fail(f"{label}: expected exact rational string 'p/q'")
    if len(val) == 0 or len(val) > MAX_RAT_LEN:
        fail(f"{label}: rational string length out of bounds")
    parts = val.split("/")
    if len(parts) != 2:
        fail(f"{label}: malformed rational string")
    num_s, den_s = parts
    neg = False
    if num_s.startswith("-"):
        neg = True
        num_s = num_s[1:]
        if num_s == "0":
            fail(f"{label}: negative zero forbidden")
    num = parse_strict_uint_str(num_s, f"{label}.num", allow_zero=True)
    den = parse_strict_uint_str(den_s, f"{label}.den", allow_zero=False)
    if neg:
        num = -num
    f = Fraction(num, den)
    if f.numerator != num or f.denominator != den:
        fail(f"{label}: rational string must be in lowest terms")
    return f


def require_dict(val, label: str) -> dict:
    if not isinstance(val, dict):
        fail(f"{label}: expected JSON object")
    return val


def require_list(val, label: str) -> list:
    if not isinstance(val, list):
        fail(f"{label}: expected JSON array")
    return val


def require_str(val, label: str) -> str:
    if not isinstance(val, str):
        fail(f"{label}: expected JSON string")
    return val


def require_bool(val, label: str) -> bool:
    if not isinstance(val, bool):
        fail(f"{label}: expected JSON boolean")
    return val


def format_decimal_trunc(f: Fraction, digits: int) -> str:
    if f < 0:
        fail("format_decimal_trunc expects nonnegative fraction")
    scale = 10 ** digits
    scaled = (f.numerator * scale) // f.denominator
    return f"{scaled // scale}.{scaled % scale:0{digits}d}"


def build_comb_fact(maxk: int):
    fact = [1] * (maxk + 1)
    for k in range(1, maxk + 1):
        fact[k] = fact[k - 1] * k
    comb = [[0] * (maxk + 1) for _ in range(maxk + 1)]
    for n in range(maxk + 1):
        comb[n][0] = 1
        comb[n][n] = 1
        for k in range(1, n):
            comb[n][k] = comb[n - 1][k - 1] + comb[n - 1][k]
    return fact, comb


def monomial_to_bernstein(coeffs, comb):
    deg = len(coeffs) - 1
    B = [Fraction(0, 1)] * (deg + 1)
    for j in range(deg + 1):
        s = Fraction(0, 1)
        for k in range(j + 1):
            s += coeffs[k] * comb[j][k] / comb[deg][k]
        B[j] = s
    return B


def bernstein_split(B):
    n = len(B)
    tri = [list(B)]
    for r in range(1, n):
        prev = tri[-1]
        tri.append([(prev[i] + prev[i + 1]) / 2 for i in range(n - r)])
    return [tri[r][0] for r in range(n)], [tri[n - 1 - r][r] for r in range(n)]


def prove_nonneg_bernstein(B, max_depth: int):
    stack = [(B, 0)]
    subs = 0
    while stack:
        cur, depth = stack.pop()
        if min(cur) >= 0:
            continue
        if cur[0] < 0 or cur[-1] < 0:
            return False, subs
        if depth >= max_depth:
            return False, subs
        L_b, R_b = bernstein_split(cur)
        subs += 1
        stack.append((R_b, depth + 1))
        stack.append((L_b, depth + 1))
    return True, subs


def verify_cert_obj(cert, check_convolution: bool = True) -> dict:
    root = require_dict(cert, "root")
    if require_str(root.get("schema_version"), "schema_version") != "c1c_lb_cert_v1":
        fail("schema_version mismatch")
    if require_str(root.get("constant_id"), "constant_id") != "1c":
        fail("constant_id mismatch")
    if require_str(root.get("bound_type"), "bound_type") != "lower":
        fail("bound_type mismatch")
    if require_bool(root.get("unconditional"), "unconditional") is not True:
        fail("unconditional must be true for C_1c LB")

    # 1. Hardcoded canonical SHA-256 pin of [Sag2026] SOTA reference
    sref = require_dict(root.get("sota_reference"), "sota_reference")
    sref_sha_claimed = require_str(root.get("sota_reference_sha256"), "sota_reference_sha256")
    sref_sha_actual = hashlib.sha256(canonical_json_str(sref).encode("utf-8")).hexdigest()
    if sref_sha_claimed != PINNED_SOTA_REF_SHA256:
        fail("sota_reference_sha256 pin mismatch")
    if sref_sha_actual != PINNED_SOTA_REF_SHA256:
        fail("sota_reference canonical SHA-256 mismatch")
    sag_bound = parse_rat(sref.get("bound"), "sota_reference.bound")

    # 2. Parse construction parameters
    con = require_dict(root.get("construction"), "construction")
    D = parse_bounded_int(con.get("degree"), 1, 40, "degree")
    B_t = parse_bounded_int(con.get("t1_bits"), 10, 256, "t1_bits")
    B_s = parse_bounded_int(con.get("s_bits"), 10, 512, "s_bits")
    B_c = parse_bounded_int(con.get("coeff_bits"), 10, 512, "coeff_bits")
    t1_num = parse_signed_int_str(con.get("t1_num"), "t1_num")
    T_int = parse_signed_int_str(con.get("T_int"), "T_int")
    margin = parse_rat(con.get("margin"), "margin")
    claimed_lb = parse_rat(con.get("claimed_lb"), "claimed_lb")

    if t1_num <= 0 or T_int <= 0 or margin < 0:
        fail("t1_num, T_int must be > 0 and margin >= 0")

    scale_t = 1 << B_t
    scale_s = 1 << B_s
    scale_c = 1 << B_c
    t1_q = Fraction(t1_num, scale_t)
    s_q = Fraction(1, scale_s)
    T_q = Fraction(T_int, scale_c)
    T_cert = T_q - margin
    if not (T_cert > 0):
        fail("T_cert must be strictly positive")

    bpts_h = [
        t1_q, 1 - 5 * t1_q, 2 * t1_q, 1 - 4 * t1_q, 3 * t1_q,
        1 - 3 * t1_q, 4 * t1_q, 1 - 2 * t1_q, 5 * t1_q, 1 - t1_q,
        1 + s_q / 2,
    ]
    if not (s_q / 2 < bpts_h[0]):
        fail("Spike [-s/2, s/2] overlaps support of h")
    for i in range(len(bpts_h) - 1):
        if not (bpts_h[i] < bpts_h[i + 1]):
            fail(f"Breakpoints not strictly increasing at index {i}")

    pcs_raw = require_list(con.get("pieces_v_int"), "pieces_v_int")
    if len(pcs_raw) != 9:
        fail("pieces_v_int must have exactly 9 polynomial pieces")
    pieces_v_int = []
    for i in range(9):
        row_raw = require_list(pcs_raw[i], f"pieces_v_int[{i}]")
        if len(row_raw) != D + 1:
            fail(f"pieces_v_int[{i}] must have degree+1 coefficients")
        pieces_v_int.append([parse_signed_int_str(row_raw[k], f"c[{i}][{k}]") for k in range(D + 1)])

    fact, comb = build_comb_fact(2 * D + 2)

    # 3. Certify h(x) >= 0 on all 10 pieces (exact Bernstein) AND compute exact total mass
    M_exact = Fraction(0, 1)
    h_subs = 0
    for i in range(9):
        L = bpts_h[i + 1] - bpts_h[i]
        c_u = []
        Lp = Fraction(1, 1)
        for k in range(D + 1):
            ck = Fraction(pieces_v_int[i][k], scale_c) * Lp
            c_u.append(ck)
            M_exact += ck * L / (k + 1)
            Lp *= L
        ok, subs = prove_nonneg_bernstein(monomial_to_bernstein(c_u, comb), 16)
        h_subs += subs
        if not ok:
            fail(f"Piece {i} failed exact Bernstein nonnegativity h(x) >= 0")
    M_exact += (bpts_h[10] - bpts_h[9]) * T_q
    total_mass = Fraction(1, 1) + M_exact
    bound_cert = T_cert / (total_mass * total_mass)

    if not (bound_cert >= claimed_lb):
        fail("Certified bound_cert < claimed_lb")
    if not (claimed_lb > sag_bound):
        fail("claimed_lb does not strictly improve [Sag2026] exact bound")

    total_cells_01 = 0
    g_subs = 0
    if check_convolution:
        # 4. Exact Heaviside distributional autocorrelation g(t) = int f(x) f(x+t) dx
        all_pieces = [(-s_q / 2, s_q / 2, [Fraction(scale_s, 1)])]
        for i in range(9):
            all_pieces.append((bpts_h[i], bpts_h[i + 1], [Fraction(c, scale_c) for c in pieces_v_int[i]]))
        all_pieces.append((bpts_h[9], bpts_h[10], [T_q]))

        jumps = {}
        for a_p, b_p, cs_v in all_pieces:
            L = b_p - a_p
            deg = len(cs_v) - 1
            if a_p not in jumps:
                jumps[a_p] = [Fraction(0, 1)] * (D + 1)
            if b_p not in jumps:
                jumps[b_p] = [Fraction(0, 1)] * (D + 1)
            ja = jumps[a_p]
            jb = jumps[b_p]
            for r in range(deg + 1):
                ja[r] += cs_v[r] * fact[r]
            L_pows = [Fraction(1, 1)] * (deg + 1)
            for m in range(1, deg + 1):
                L_pows[m] = L_pows[m - 1] * L
            for r in range(deg + 1):
                val = Fraction(0, 1)
                for k in range(r, deg + 1):
                    val += cs_v[k] * (fact[k] // fact[k - r]) * L_pows[k - r]
                jb[r] -= val

        bp_list = sorted(jumps.keys())
        lag_jumps = {}
        for bp in bp_list:
            cp = jumps[bp]
            deg_p = D
            while deg_p >= 0 and cp[deg_p] == 0:
                deg_p -= 1
            if deg_p < 0:
                continue
            for bq in bp_list:
                cq = jumps[bq]
                deg_q = D
                while deg_q >= 0 and cq[deg_q] == 0:
                    deg_q -= 1
                if deg_q < 0:
                    continue
                tau = bq - bp
                if tau not in lag_jumps:
                    lag_jumps[tau] = [Fraction(0, 1)] * (2 * D + 2)
                jt = lag_jumps[tau]
                for r in range(deg_p + 1):
                    cr = -cp[r] if (r % 2 == 0) else cp[r]
                    if cr == 0:
                        continue
                    for s in range(deg_q + 1):
                        if cq[s] != 0:
                            jt[r + s + 1] += cr * cq[s]

        taus = sorted(lag_jumps.keys())
        KMAX = 2 * D + 1
        A = [Fraction(0, 1)] * (KMAX + 1)
        covered_start = None
        covered_end = None

        for idx_t in range(len(taus)):
            tau = taus[idx_t]
            jt = lag_jumps[tau]
            for k in range(KMAX + 1):
                A[k] += jt[k]
            if idx_t + 1 < len(taus):
                tau_nxt = taus[idx_t + 1]
                dt = tau_nxt - tau
                if tau_nxt > 0 and tau < 1:
                    if tau < 0 or tau_nxt > 1:
                        fail("Lag mesh must align exactly with endpoints 0 and 1")
                    if covered_start is None:
                        covered_start = tau
                    elif covered_end != tau:
                        fail("Gap in [0, 1] lag cell coverage")
                    covered_end = tau_nxt
                    total_cells_01 += 1

                    dt_p = Fraction(1, 1)
                    c_loc = []
                    for k in range(KMAX + 1):
                        c_loc.append(A[k] * dt_p / fact[k])
                        dt_p *= dt
                    deg = KMAX
                    while deg > 0 and c_loc[deg] == 0:
                        deg -= 1
                    c_sub = c_loc[: deg + 1]
                    c_sub[0] -= T_cert
                    ok, subs = prove_nonneg_bernstein(monomial_to_bernstein(c_sub, comb), 16)
                    g_subs += subs
                    if not ok:
                        fail(f"Lag cell {total_cells_01} failed exact Bernstein g(t) >= T_cert")

                dt_pows = [Fraction(1, 1)] * (KMAX + 1)
                for m in range(1, KMAX + 1):
                    dt_pows[m] = dt_pows[m - 1] * dt / m
                A_new = [Fraction(0, 1)] * (KMAX + 1)
                for j in range(KMAX + 1):
                    s = Fraction(0, 1)
                    for k in range(j, KMAX + 1):
                        if A[k] != 0:
                            s += A[k] * dt_pows[k - j]
                    A_new[j] = s
                A = A_new

        # End-of-support exact zero self-check
        for k in range(KMAX + 1):
            if A[k] != 0:
                fail("Heaviside sweep failed end-of-support identically-zero identity")
        if covered_start != Fraction(0, 1) or covered_end != Fraction(1, 1):
            fail("Lag cells did not cover exact [0, 1]")

        dw = require_dict(root.get("derived_witness"), "derived_witness")
        if parse_bounded_int(dw.get("total_lag_cells_01"), 1, 1000, "dw.cells") != total_cells_01:
            fail("derived_witness.total_lag_cells_01 mismatch")

    return {
        "sref_sha": sref_sha_actual,
        "bound_cert": bound_cert,
        "claimed_lb": claimed_lb,
        "sag_bound": sag_bound,
        "gain": claimed_lb - sag_bound,
        "total_cells_01": total_cells_01,
        "h_subs": h_subs,
        "g_subs": g_subs,
    }


def expect_reject(name: str, fn) -> None:
    try:
        fn()
    except VerificationError:
        return
    fail(f"Negative control {name} FAILED TO REJECT")


def run_negative_controls(base_cert: dict) -> int:
    # NC-01..NC-08: Strict JSON parser exploits
    expect_reject("NC-01_float_literal", lambda: strict_json_loads('{"x": 0.410378}'))
    expect_reject("NC-02_sci_notation", lambda: strict_json_loads('{"x": 1E-32}'))
    expect_reject("NC-03_nan_token", lambda: strict_json_loads('{"x": NaN}'))
    expect_reject("NC-04_nested_dup_key", lambda: strict_json_loads('{"a": {"k": 1, "k": 2}}'))
    expect_reject("NC-05_invalid_unicode", lambda: strict_json_loads('{"s": "\\uZZZZ"}'))
    expect_reject("NC-06_lone_surrogate", lambda: strict_json_loads('{"s": "\\uD800"}'))
    expect_reject("NC-07_non_ascii_digit", lambda: parse_rat("\u0661/2", "nc07"))
    expect_reject("NC-08_superscript_digit", lambda: parse_rat("\u00b2/3", "nc08"))

    # NC-09: Claim unconditional=false
    c = copy.deepcopy(base_cert)
    c["unconditional"] = False
    expect_reject("NC-09_unconditional_false", lambda: verify_cert_obj(c, False))

    # NC-10: Forge SOTA reference bound (SHA-256 pin mismatch)
    c = copy.deepcopy(base_cert)
    c["sota_reference"]["bound"] = "1/3"
    expect_reject("NC-10_forged_sota_pin", lambda: verify_cert_obj(c, False))

    # NC-11: Negative h(x) at left endpoint (piece 0 c[0] = -1)
    c = copy.deepcopy(base_cert)
    c["construction"]["pieces_v_int"][0][0] = "-1"
    expect_reject("NC-11_negative_h_piece", lambda: verify_cert_obj(c, False))

    # NC-12: Invalid t1 breaking breakpoint ordering (t1 = 1/5 => 1 - 5*t1 == 0 < t1)
    c = copy.deepcopy(base_cert)
    c["construction"]["t1_num"] = str((1 << 72) // 5)
    expect_reject("NC-12_breakpoint_disorder", lambda: verify_cert_obj(c, False))

    # NC-13: Claimed LB above certified bound_cert
    c = copy.deepcopy(base_cert)
    c["construction"]["claimed_lb"] = "4103782/10000000"
    expect_reject("NC-13_unjustified_lb", lambda: verify_cert_obj(c, False))

    # NC-14: Claimed LB not beating [Sag2026]
    c = copy.deepcopy(base_cert)
    c["construction"]["claimed_lb"] = "410378/1000000"
    expect_reject("NC-14_no_sota_gain", lambda: verify_cert_obj(c, False))

    # NC-15: FULL CONVOLUTION FORGERY — lower piece 4 constant term so h >= 0 and mass ratio PASS,
    # ONLY g(t) >= T_cert fails in exact Heaviside+Bernstein!
    c = copy.deepcopy(base_cert)
    c40 = int(c["construction"]["pieces_v_int"][4][0])
    c["construction"]["pieces_v_int"][4][0] = str(c40 - (1 << 145))
    expect_reject("NC-15_forged_g_below_T", lambda: verify_cert_obj(c, True))

    # NC-16: Negative margin
    c = copy.deepcopy(base_cert)
    c["construction"]["margin"] = "-1/1000"
    expect_reject("NC-16_negative_margin", lambda: verify_cert_obj(c, False))

    # NC-17: Raw int where integer-string required
    c = copy.deepcopy(base_cert)
    c["construction"]["T_int"] = 12345
    expect_reject("NC-17_raw_int_str", lambda: verify_cert_obj(c, False))

    # NC-18: Out-of-bounds integer narrowing attack
    c = copy.deepcopy(base_cert)
    c["construction"]["degree"] = 10**40
    expect_reject("NC-18_huge_int_bounds", lambda: verify_cert_obj(c, False))

    return 18


def main() -> int:
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else (Path(__file__).resolve().parent / "c1c_lb_cert.json")
    try:
        raw_bytes = cert_path.read_bytes()
        cert_sha = hashlib.sha256(raw_bytes).hexdigest()
        cert = strict_json_loads(raw_bytes.decode("utf-8"))
        res = verify_cert_obj(cert, check_convolution=True)
        nc_passed = run_negative_controls(cert)
    except (VerificationError, UnicodeDecodeError, OSError) as exc:
        print(f"REJECTED: {exc}")
        return 1

    print("C_1c LB INDEPENDENT VERIFICATION")
    print(f"CERT_SHA256: {cert_sha}")
    print(f"SOTA_PIN_SHA256: {res['sref_sha']}")
    print("UNCONDITIONAL: true")
    print(f"LAG_CELLS_01: {res['total_cells_01']}")
    print(f"BERNSTEIN_SPLITS: h={res['h_subs']} g={res['g_subs']}")
    print(f"CERT_BOUND_DEC40: {format_decimal_trunc(res['bound_cert'], 40)}")
    print(f"CLAIMED_LB_DEC40: {format_decimal_trunc(res['claimed_lb'], 40)}")
    print(f"SAG2026_LB_DEC40: {format_decimal_trunc(res['sag_bound'], 40)}")
    print(f"STRICT_GAIN_DEC40: {format_decimal_trunc(res['gain'], 40)}")
    print(f"NEGATIVE_CONTROLS: {nc_passed}/{nc_passed} REJECTED")
    print("VERDICT: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
