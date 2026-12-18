#!/usr/bin/env python3
"""Independent zero-float verifier (Engine 1: pure Python 3 stdlib) for WR #79 (C_84b UB).

Certifies C_84b <= 37979247/20000000 = 1.89896235 < 1.898963 (PR #1105) < 1.89896792 (PR #1060) < 1.898969 ([SDP2026c], main),
conditional on the Apache-2.0 [SDP2026c] Lean 4 analytic bridge (keeping c=10103/100000, s=26/23,
D=59749/1000, shift=4/5, fast=6 identical to [SDP2026c], with lowered cutoff a=1/5 <= 1, R_cut=18,
and 1-line adapted RealPlace.credit_min credit(1) >= 1/8 => loss(1) = 7*ln(2) <= 5) via:
  1. Exact Plan.ha' (0 < a <= 1), adapted RealPlace.credit_min (credit(1) >= 1/8, 7*ln(2) <= 5),
     Gamma(26/23) & sharper_gamma (a^s <= B*Gamma(s)),
  2. Exact Tail (z >= R_cut^2 = 324),
  3. Exact moment recurrence, Toll, Fee, Charge.height_fee, Plan.Ready.mass, ReserveGap.rate_ceiling
     (ln(plan_J) <= 2081/1000 & plan_J <= exp_lo(2081/1000)), truncZ(8/20), Mean <= -2, Energy <= 10.32, ReserveGap,
  4. Exact Mobius polynomial Far proof (uniform, tiny, small, medium, distant, lower >= -37/100, 3 ordered cases),
  5. Exact Bernstein upper-bound chord-sag + double-slope center-tangent Compact cover over [0, 18]^2.

Zero floats, zero external packages, zero assert statements.
"""
import copy
from fractions import Fraction
import hashlib
from math import comb, factorial
from pathlib import Path
import sys

MAX_JSON_DEPTH = 64
MAX_INT_DIGITS = 2000
MAX_RAT_LEN = 4096
D_PREC = 10**20
D_TAN = 10**12

PINNED_BRIDGE_SHA256 = "6a1f112152c3c9ec47371c65bef0d04e76286dc6dfda95160e5f92626370f8ca"


class VerificationError(Exception):
    pass


def fail(msg: str) -> None:
    raise VerificationError(msg)


# ---------------------------------------------------------------------------
# Strict Zero-Float RFC-8259 JSON Parser (pure Python, zero json module)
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
            fail(f"JSON trailing data at offset {self.i}")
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
                fail("JSON invalid hex digit in unicode escape")
            val = (val << 4) | d
        self.i += 4
        return val

    def parse_string(self) -> str:
        if self.i >= self.n or self.s[self.i] != '"':
            fail("JSON expected opening quote")
        self.i += 1
        out = []
        while self.i < self.n:
            c = self.s[self.i]
            self.i += 1
            if c == '"':
                return "".join(out)
            if ord(c) < 0x20:
                fail("JSON unescaped control character in string")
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
                        cp = 0x10000 + ((code - 0xD800) << 10) + (low - 0xDC00)
                        out.append(chr(cp))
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
                fail("JSON trailing minus sign")
        if self.s[self.i] == "0":
            self.i += 1
            if self.i < self.n and "0" <= self.s[self.i] <= "9":
                fail("JSON leading zero in integer")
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
            fail("JSON integer exceeds maximum digit cap")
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
                fail("JSON expected object key string")
            key = self.parse_string()
            if key in obj:
                fail(f"JSON duplicate key: {key}")
            self.skip_ws()
            if self.i >= self.n or self.s[self.i] != ":":
                fail("JSON expected ':' after key")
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
        items = []
        for k in sorted(obj.keys()):
            items.append(canonical_json_str(k) + ":" + canonical_json_str(obj[k]))
        return "{" + ",".join(items) + "}"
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


def get_req(obj, key: str, ctx: str):
    if not isinstance(obj, dict):
        fail(f"{ctx}: expected JSON object")
    if key not in obj:
        fail(f"{ctx}: missing required key {key}")
    return obj[key]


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


def parse_rat(val, label: str) -> Fraction:
    if not isinstance(val, str):
        fail(f"{label}: expected exact rational string 'p/q'")
    if len(val) == 0 or len(val) > MAX_RAT_LEN:
        fail(f"{label}: rational string length out of bounds")
    parts = val.split("/")
    if len(parts) != 2:
        fail(f"{label}: malformed rational string")
    num_s, den_s = parts[0], parts[1]
    neg = False
    if num_s.startswith("-"):
        neg = True
        num_s = num_s[1:]
    num = parse_strict_uint_str(num_s, label + ".num", allow_zero=not neg)
    den = parse_strict_uint_str(den_s, label + ".den", allow_zero=False)
    return Fraction(-num if neg else num, den)


def format_decimal_trunc(r: Fraction, digits: int) -> str:
    neg = r < 0
    ar = -r if neg else r
    scale = 10**digits
    scaled = (ar.numerator * scale) // ar.denominator
    ip = scaled // scale
    fp = scaled % scale
    return f"{'-' if neg else ''}{ip}.{fp:0{digits}d}"


# ---------------------------------------------------------------------------
# Exact Zero-Float Outward-Rounded Elementary Bounds & Polynomial Primitives
# ---------------------------------------------------------------------------
def floor_rat(x: Fraction, dp: int = D_PREC) -> Fraction:
    return Fraction((x.numerator * dp) // x.denominator, dp)


def ceil_rat(x: Fraction, dp: int = D_PREC) -> Fraction:
    return Fraction(-((-x.numerator * dp) // x.denominator), dp)


_LN2_CACHE = [None, None]


def atanh_ln_bounds(x: Fraction, terms: int = 16):
    if x <= 0:
        fail("atanh_ln_bounds requires x > 0")
    if x == 1:
        return Fraction(0), Fraction(0)
    if x < 1:
        lo, hi = atanh_ln_bounds(Fraction(1, 1) / x, terms)
        return -hi, -lo
    p2 = 0
    z = x
    while z > 2:
        z /= 2
        p2 += 1
    z_lo = floor_rat(z, D_PREC)
    z_hi = ceil_rat(z, D_PREC)
    if z_lo < 1:
        z_lo = Fraction(1)

    def atanh_series(zv: Fraction, is_hi: bool) -> Fraction:
        y = (zv - 1) / (zv + 1)
        y2 = y * y
        acc = Fraction(0)
        yp = y
        for k in range(terms):
            tk = yp / (2 * k + 1)
            acc = ceil_rat(acc + tk, D_PREC) if is_hi else floor_rat(acc + tk, D_PREC)
            yp = ceil_rat(yp * y2, D_PREC) if is_hi else floor_rat(yp * y2, D_PREC)
        if not is_hi:
            return 2 * acc
        rem = ceil_rat(yp / ((2 * terms + 1) * (1 - y2)), D_PREC)
        return 2 * (acc + rem)

    lo_z = atanh_series(z_lo, False)
    hi_z = atanh_series(z_hi, True)
    if p2 == 0:
        return lo_z, hi_z
    if _LN2_CACHE[0] is None:
        y2 = Fraction(1, 3)
        y22 = Fraction(1, 9)
        a2 = Fraction(0)
        yp = y2
        for k in range(22):
            a2 += yp / (2 * k + 1)
            yp *= y22
        _LN2_CACHE[0] = floor_rat(2 * a2, D_PREC)
        _LN2_CACHE[1] = ceil_rat(2 * (a2 + yp / (45 * (1 - y22))), D_PREC)
    return lo_z + p2 * _LN2_CACHE[0], hi_z + p2 * _LN2_CACHE[1]


def exp_pos_bounds(x: Fraction, terms: int = 16):
    if x < 0:
        fail("exp_pos_bounds requires x >= 0")
    if x == 0:
        return Fraction(1), Fraction(1)
    m = 0
    z = x
    while z > Fraction(1, 2):
        z /= 2
        m += 1
    al = Fraction(0)
    ah = Fraction(0)
    tl = Fraction(1)
    th = Fraction(1)
    for k in range(terms):
        al += tl
        ah += th
        tl = floor_rat(tl * z / (k + 1), D_PREC)
        th = ceil_rat(th * z / (k + 1), D_PREC)
    lo = floor_rat(al, D_PREC)
    hi = ceil_rat(ah + 2 * th, D_PREC)
    for _ in range(m):
        lo = floor_rat(lo * lo, D_PREC)
        hi = ceil_rat(hi * hi, D_PREC)
    return lo, hi


def exp_neg_bounds(x: Fraction, terms: int = 16):
    if x < 0:
        fail("exp_neg_bounds requires x >= 0")
    if x > 45:
        lp, _ = exp_pos_bounds(Fraction(45), terms)
        return Fraction(0), ceil_rat(Fraction(1, 1) / lp, D_PREC)
    lp, hp = exp_pos_bounds(x, terms)
    return floor_rat(Fraction(1, 1) / hp, D_PREC), ceil_rat(Fraction(1, 1) / lp, D_PREC)


def root23_bounds(q: Fraction, prec_den: int):
    if q <= 0:
        fail("root23_bounds requires q > 0")
    tn = q.numerator * (prec_den**23)
    td = q.denominator
    lo_i = 0
    hi_i = max(2, prec_den)
    while (hi_i**23) * td <= tn:
        hi_i *= 2
    while lo_i + 1 < hi_i:
        mid = (lo_i + hi_i) // 2
        if (mid**23) * td <= tn:
            lo_i = mid
        else:
            hi_i = mid
    return Fraction(lo_i, prec_den), Fraction(hi_i, prec_den)


def p_add(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else Fraction(0)) + (q[i] if i < len(q) else Fraction(0)) for i in range(n)]


def p_mul(p, q):
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a_ in enumerate(p):
        if a_ == 0:
            continue
        for j, b_ in enumerate(q):
            out[i + j] += a_ * b_
    return out


def p_pow(p, k: int):
    res = [Fraction(1)]
    for _ in range(k):
        res = p_mul(res, p)
    return res


def p_scale(p, c_: Fraction):
    return [c_ * x for x in p]


def mobius_poly_nonneg(num_poly, a_lo: Fraction, a_hi):
    deg = len(num_poly) - 1
    while deg > 0 and num_poly[deg] == 0:
        deg -= 1
    poly = num_poly[: deg + 1]
    if a_hi is None:
        res = [Fraction(0)]
        xp = [Fraction(1)]
        lin = [a_lo, Fraction(1)]
        for c_ in poly:
            res = p_add(res, p_scale(xp, c_))
            xp = p_mul(xp, lin)
        return all(x >= 0 for x in res)
    res = [Fraction(0)]
    for k, c_ in enumerate(poly):
        if c_ == 0:
            continue
        term = p_mul(p_pow([a_lo, a_hi], k), p_pow([Fraction(1), Fraction(1)], deg - k))
        res = p_add(res, p_scale(term, c_))
    return all(x >= 0 for x in res)


def poly_bernstein_max(coeffs, a_v: Fraction, b_v: Fraction) -> Fraction:
    deg = len(coeffs) - 1
    while deg > 0 and coeffs[deg] == 0:
        deg -= 1
    h = b_v - a_v
    poly = [coeffs[deg]]
    for k in range(deg - 1, -1, -1):
        nxt = [Fraction(0)] * (len(poly) + 1)
        for i, ci in enumerate(poly):
            nxt[i] += ci * a_v
            nxt[i + 1] += ci * h
        nxt[0] += coeffs[k]
        poly = nxt
    bern = [Fraction(0)] * (deg + 1)
    for j in range(deg + 1):
        pj = poly[j]
        if pj == 0:
            continue
        cdj = comb(deg, j)
        for i in range(j, deg + 1):
            bern[i] += pj * comb(i, j) / cdj
    return ceil_rat(max(bern), D_PREC)


# ---------------------------------------------------------------------------
# Core WR #79 (C_84b UB) Certificate Verification
# ---------------------------------------------------------------------------
def verify_cert_obj(cert):
    if not isinstance(cert, dict):
        fail("Top-level certificate must be a JSON object")
    if parse_bounded_int(get_req(cert, "schema_version", "cert"), 1, 1, "schema_version") != 1:
        fail("schema_version must be 1")
    if parse_bounded_int(get_req(cert, "wr_number", "cert"), 79, 79, "wr_number") != 79:
        fail("wr_number must be 79")
    if get_req(cert, "constant_id", "cert") != "84b":
        fail("constant_id must be '84b'")
    if get_req(cert, "side", "cert") != "upper_bound":
        fail("side must be 'upper_bound'")
    uncond = get_req(cert, "unconditional", "cert")
    if not isinstance(uncond, bool) or uncond is not False:
        fail("unconditional must be false for C_84b conditional on [SDP2026c] Lean 4 bridge")

    ub = get_req(cert, "upstream_bridge", "cert")
    if not isinstance(ub, dict):
        fail("upstream_bridge must be an object")
    ub_sha_actual = hashlib.sha256(canonical_json_str(ub).encode("utf-8")).hexdigest()
    ub_sha_decl = get_req(cert, "upstream_bridge_sha256", "cert")
    if ub_sha_decl != PINNED_BRIDGE_SHA256 or ub_sha_actual != PINNED_BRIDGE_SHA256:
        fail("upstream_bridge SHA-256 mismatch against pinned [SDP2026c] constants")

    params = get_req(cert, "parameters", "cert")
    if not isinstance(params, dict):
        fail("parameters must be an object")

    R_cut = parse_bounded_int(get_req(params, "R_cut", "params"), 10, 64, "R_cut")
    c = parse_rat(get_req(params, "c", "params"), "c")
    s = parse_rat(get_req(params, "s", "params"), "s")
    D = parse_rat(get_req(params, "D", "params"), "D")
    a = parse_rat(get_req(params, "a", "params"), "a")
    fast = parse_rat(get_req(params, "fast", "params"), "fast")
    B = parse_rat(get_req(params, "B", "params"), "B")
    c_sh = parse_rat(get_req(params, "c_sh", "params"), "c_sh")
    toll = parse_rat(get_req(params, "toll", "params"), "toll")
    plan_J = parse_rat(get_req(params, "plan_J", "params"), "plan_J")
    C_unif = parse_rat(get_req(params, "far_C_unif", "params"), "far_C_unif")
    C_tiny = parse_rat(get_req(params, "far_C_tiny", "params"), "far_C_tiny")
    C_med = parse_rat(get_req(params, "far_C_med", "params"), "far_C_med")
    C_dist = parse_rat(get_req(params, "far_C_dist", "params"), "far_C_dist")
    delta_extra = parse_rat(get_req(params, "delta_extra", "params"), "delta_extra")
    claimed_ub = parse_rat(get_req(params, "claimed_ub", "params"), "claimed_ub")
    sota_main = parse_rat(get_req(params, "sota_main_ub", "params"), "sota_main_ub")
    sota_pr1060 = parse_rat(get_req(params, "sota_pr1060_ub", "params"), "sota_pr1060_ub")
    sota_pr1105 = parse_rat(get_req(params, "sota_pr1105_ub", "params"), "sota_pr1105_ub")

    # Verify fixed [SDP2026c] bridge invariants
    if c != parse_rat(get_req(ub, "c_fixed", "ub"), "ub.c"):
        fail("c must match [SDP2026c] fixed c")
    if s != parse_rat(get_req(ub, "s_fixed", "ub"), "ub.s"):
        fail("s must match [SDP2026c] fixed s")
    if D != parse_rat(get_req(ub, "D_fixed", "ub"), "ub.D"):
        fail("D must match [SDP2026c] fixed D")
    fast_cap = parse_rat(get_req(ub, "fast_cap", "ub"), "ub.fast_cap")
    if fast <= 0 or fast > fast_cap:
        fail("fast rate cap exceeds [SDP2026c] room bound")
    if a <= 0 or a > 1:
        fail("Plan.ha' failed: a must satisfy 0 < a <= 1")
    if B <= 0 or plan_J <= 0:
        fail("B, plan_J must be positive")
    # Adapted RealPlace.credit_min: credit(1) = B*(1/s - a^2/(s+2)) >= 1/8 => loss(1) = 7*ln(2) <= 5
    ln2_lo, ln2_hi = atanh_ln_bounds(Fraction(2), 20)
    credit_1 = B * (Fraction(1, 1) / s - (a * a) / (s + 2))
    credit_min_req = parse_rat(get_req(ub, "credit_min_adapted", "ub"), "ub.credit_min")
    loss_1_budget = parse_rat(get_req(ub, "loss_1_budget", "ub"), "ub.loss_1_budget")
    if credit_min_req < Fraction(1, 8) or credit_1 < credit_min_req:
        fail("RealPlace.credit_min (adapted 1/8) failed: credit(1) < 1/8")
    if 7 * ln2_hi > loss_1_budget:
        fail("RealPlace.loss(1) = 7*ln(2) exceeds loss_1_budget")

    rates_raw = get_req(params, "rates", "params")
    fees_raw = get_req(params, "fees", "params")
    u_raw = get_req(params, "u_coeffs", "params")
    if not (isinstance(rates_raw, list) and isinstance(fees_raw, list) and isinstance(u_raw, list)):
        fail("rates, fees, u_coeffs must be lists")
    if len(rates_raw) == 0 or len(rates_raw) != len(fees_raw) or len(rates_raw) > 32:
        fail("invalid atom list length")
    if len(u_raw) == 0 or len(u_raw) > 32:
        fail("invalid u_coeffs length")
    rates = [parse_rat(x, f"rates[{i}]") for i, x in enumerate(rates_raw)]
    fees = [parse_rat(x, f"fees[{i}]") for i, x in enumerate(fees_raw)]
    u_coeffs = [parse_rat(x, f"u_coeffs[{i}]") for i, x in enumerate(u_raw)]
    for i, (rk, fk) in enumerate(zip(rates, fees)):
        if rk <= 0 or rk > fast:
            fail(f"rates[{i}] outside (0, fast]")
        if fk <= 0:
            fail(f"fees[{i}] must be positive")

    # 1. Exact Gamma(26/23) bounds & sharper_gamma: a^s <= B * Gamma(s)
    r16_lo, r16_hi = root23_bounds(Fraction(16**3, 1), 10**11)
    acc_g = Fraction(0)
    tg = Fraction(1)
    for k in range(80):
        acc_g += tg / (s + k)
        tg = tg * (-16) / (k + 1)
    Sg_lo = acc_g
    Sg_hi = acc_g + tg / (s + 80)
    _, e16_hi = exp_neg_bounds(Fraction(16), 24)
    Gamma_lo = floor_rat(16 * r16_lo * Sg_lo, D_PREC)
    Gamma_hi = ceil_rat(16 * r16_hi * Sg_hi + 16 * r16_hi * e16_hi / (16 - (s - 1)), D_PREC)
    if Gamma_lo <= 0 or Gamma_lo >= Gamma_hi:
        fail("Gamma(26/23) enclosure invalid")
    _, ra_hi = root23_bounds(a**3, 10**11)
    if a * ra_hi > B * Gamma_lo:
        fail("sharper_gamma failed: a^s > B * Gamma(s)")

    # 2. Exact Tail (z >= R_cut^2)
    slow_fee = sum((fk for rk, fk in zip(rates, fees) if rk <= a), Fraction(0))
    if a * R_cut * R_cut <= s - 1 or B > slow_fee * (a * R_cut * R_cut - (s - 1)):
        fail("Tail inequality failed for z >= R_cut^2")

    # 3. Exact moment recurrence, Toll, Fee, truncZ(8/20), Mean <= -2, Energy <= 10.32, ReserveGap
    k_p = 2 * s * c
    q_p = 2 * s - 1
    m_y = [Fraction(1)]
    for i in range(len(u_coeffs) + 2):
        m_y.append(m_y[-1] * (k_p - c + i) / (k_p + i))
    avg_stat = c_sh * (1 - 2 * m_y[1]) + sum(
        (u_coeffs[idx] * (m_y[idx + 1] - m_y[idx + 2]) for idx in range(len(u_coeffs))),
        Fraction(0),
    )
    if toll >= 0 or 2 * s * (avg_stat + Fraction(1, 10**8)) > toll:
        fail("toll_le failed")
    base_J = B / (a * (s - 1))
    total_cost = base_J + sum((fk / rk for rk, fk in zip(rates, fees)), Fraction(0))
    exp_mtoll_lo = sum((((-toll) ** j) / factorial(j) for j in range(6)), Fraction(0))
    if total_cost > plan_J * exp_mtoll_lo:
        fail("Fee inequality failed: total_cost > plan_J * exp(-toll)")
    if plan_J * a - B / (s - 1) < 0:
        fail("plan.A < 0")

    def truncZ(nt: int) -> Fraction:
        tot = Fraction(0)
        pk = Fraction(1)
        p2 = Fraction(1)
        dc = c
        dq = q_p * c
        for j in range(nt + 1):
            tot += (pk / p2) * (Fraction(1, 1) / dc + Fraction(1, 1) / dq)
            pk *= k_p + j
            p2 *= 2
            dc *= c + j + 1
            dq *= q_p * c + j + 1
        return tot

    tz8 = truncZ(8)
    tz20 = truncZ(20)
    _, ek_hi = exp_pos_bounds(k_p * ln2_hi, 16)
    Z_lo8 = floor_rat(tz8 / ek_hi, D_PREC)
    if Z_lo8 < parse_rat(get_req(ub, "sdp2026c_z_lo8_cap", "ub"), "ub.z_lo8"):
        fail("Z_lo8 < 17.42")
    mean_rhs = Fraction(1, 1) / (q_p * c) ** 2 - Fraction(1, 1) / (c * c) + k_p
    Z_asym_ub = Fraction(1, 1) / (q_p * c) + Fraction(1, 1) / c
    if mean_rhs > parse_rat(get_req(ub, "sdp2026c_mean_cap", "ub"), "ub.mean") * Z_asym_ub:
        fail("mean <= -2 failed")
    hf_coeff = parse_rat(get_req(ub, "sdp2026c_height_fee_coeff", "ub"), "ub.hf_coeff")
    if 2 * hf_coeff * Z_asym_ub > plan_J:
        fail("Charge.height_fee failed: 2 * (219/1000) * Z_asym_ub > plan_J")
    rm_coeff = parse_rat(get_req(ub, "sdp2026c_ready_mass_coeff", "ub"), "ub.rm_coeff")
    if c * plan_J < rm_coeff * (1 + Fraction(1, 1) / q_p):
        fail("Plan.Ready.mass failed: c * plan_J < (42/100) * (1 + 1/q_p)")
    energy_rhs = (
        q_p / (q_p * c) ** 2
        + 2 * s / (1 + q_p * c)
        + Fraction(1, 1) / (c * c)
        + 2 * s / (1 + c)
    )
    if energy_rhs > parse_rat(get_req(ub, "sdp2026c_energy_cap", "ub"), "ub.energy") * Z_lo8:
        fail("energy <= 10.32 failed")

    # Exact ReserveGap check against [SDP2026c] fine_gap baseline & rate_ceiling <= 10.65
    lnZ_lo_raw, _ = atanh_ln_bounds(tz20, 20)
    _, lnJ_hi = atanh_ln_bounds(plan_J, 20)
    lnJ_cap = parse_rat(get_req(ub, "sdp2026c_rate_ceiling_lnJ_cap", "ub"), "ub.lnJ_cap")
    exp_lnJ_cap_lo, _ = exp_pos_bounds(lnJ_cap, 20)
    if lnJ_hi > lnJ_cap or plan_J > exp_lnJ_cap_lo:
        fail("ReserveGap.rate_ceiling failed: plan_J exceeds exp(2081/1000)")
    pi_lo = parse_rat(get_req(ub, "pi_lower_d6", "ub"), "ub.pi_lo")
    _, lnDpi_hi = atanh_ln_bounds(D / pi_lo, 20)
    gap_lb = lnZ_lo_raw - k_p * ln2_hi - (1 - c) * lnDpi_hi - c * lnJ_hi
    base_gap = parse_rat(get_req(ub, "sdp2026c_fine_gap_baseline", "ub"), "ub.fine_gap")
    rate_ceil = parse_rat(get_req(ub, "sdp2026c_rate_ceiling", "ub"), "ub.rate_ceil")
    base_exp = parse_rat(get_req(ub, "sdp2026c_exponent_baseline", "ub"), "ub.base_exp")
    if delta_extra <= 0 or base_gap + rate_ceil * delta_extra > gap_lb:
        fail("ReserveGap excess insufficient for claimed delta_extra")
    if claimed_ub < base_exp - delta_extra:
        fail("claimed_ub tighter than ReserveGap bound")
    if sota_main != parse_rat(get_req(ub, "live_main_sota_ub", "ub"), "ub.main"):
        fail("sota_main_ub mismatch")
    if sota_pr1060 != parse_rat(get_req(ub, "live_pr1060_sota_ub", "ub"), "ub.pr1060"):
        fail("sota_pr1060_ub mismatch")
    if sota_pr1105 != parse_rat(get_req(ub, "live_pr1105_sota_ub", "ub"), "ub.pr1105"):
        fail("sota_pr1105_ub mismatch")
    if claimed_ub >= sota_main or claimed_ub >= sota_pr1060 or claimed_ub >= sota_pr1105:
        fail("claimed_ub does not strictly beat live main, PR #1060, and PR #1105")

    # 4. Exact Mobius polynomial Far proof (u + v >= R_cut = 16)
    deg_u = len(u_coeffs)
    N_poly = [Fraction(0)]
    for idx, ck in enumerate(u_coeffs):
        N_poly = p_add(N_poly, p_scale(p_pow([Fraction(1), Fraction(1)], deg_u - 1 - idx), ck))
    while len(N_poly) <= deg_u:
        N_poly.append(Fraction(0))
    one_p_t_d = p_pow([Fraction(1), Fraction(1)], deg_u)

    if C_unif <= 0 or C_unif > Fraction(37, 100) or c_sh > C_unif or c_sh < 0:
        fail("C_unif / c_sh outside weak_pair lower bound [-37/100]")
    P_unif = p_add(N_poly, p_scale(one_p_t_d, C_unif))
    for lo_i, hi_i in ((Fraction(0), Fraction(1)), (Fraction(1), Fraction(3)), (Fraction(3), None)):
        if not mobius_poly_nonneg(P_unif, lo_i, hi_i):
            fail("Far uniform Mobius nonnegativity failed")
    P_tiny = p_add(N_poly, p_scale(one_p_t_d, -C_tiny))
    if C_tiny <= 0 or not mobius_poly_nonneg(P_tiny, Fraction(0), Fraction(1, 25)):
        fail("Far tiny Mobius nonnegativity failed")
    if not mobius_poly_nonneg(N_poly, Fraction(0), Fraction(1, 9)):
        fail("Far small Mobius nonnegativity failed")
    tN_poly = [Fraction(0)] + N_poly
    u_half_sq = Fraction(R_cut, 2) ** 2
    u_dist_sq = (Fraction(R_cut) - Fraction(1, 3)) ** 2
    t_dist = Fraction(u_dist_sq.numerator // u_dist_sq.denominator)
    if C_med <= 0 or not mobius_poly_nonneg(p_add(tN_poly, p_scale(one_p_t_d, C_med)), u_half_sq, None):
        fail("Far medium Mobius nonnegativity failed")
    if C_dist <= 0 or not mobius_poly_nonneg(p_add(tN_poly, p_scale(one_p_t_d, C_dist)), t_dist, None):
        fail("Far distant Mobius nonnegativity failed")

    # 3 exact ordered cases (0 <= v <= u, u + v >= R_cut)
    c1_den = 1 + C_tiny + 2 * c_sh
    if c1_den <= 0:
        fail("Far case 1 denominator nonpositive")
    case1 = 1 - Fraction(1, 1) / c1_den - Fraction(26, 25) * C_dist - 2 * c_sh
    uv2 = (Fraction(R_cut) - Fraction(1, 3)) * Fraction(1, 5)
    case2 = (uv2 - 1) ** 2 - Fraction(10, 9) * C_dist + 2 * c_sh * (uv2 * uv2 - 1)
    uv3 = (Fraction(R_cut) - Fraction(1, 3)) * Fraction(1, 3)
    if uv2 <= 1 or uv3 <= 1:
        fail("Far case uv threshold invalid")
    case3 = (
        ((uv3 - 1) / uv3) ** 2
        - C_med * (Fraction(1, 1) / (uv3 * uv3) + Fraction(1, 1) / u_half_sq)
        - C_unif * (1 + Fraction(1, 1) / u_half_sq)
        + 2 * c_sh * (1 - Fraction(1, 1) / (uv3 * uv3))
    )
    if case1 <= 0 or case2 <= 0 or case3 <= 0:
        fail("Far ordered case inequality failed")

    # 5. Exact Compact Cover over [0, R_cut]^2 cap {u + v <= R_cut}
    grid_raw = get_req(cert, "compact_grid_points", "cert")
    if not isinstance(grid_raw, list) or len(grid_raw) < 2 or len(grid_raw) > 2000:
        fail("compact_grid_points invalid length")
    pts = [parse_rat(x, f"grid[{i}]") for i, x in enumerate(grid_raw)]
    if pts[0] != 0 or pts[-1] != Fraction(R_cut):
        fail("compact_grid_points must span [0, R_cut]")
    for i in range(len(pts) - 1):
        if pts[i] >= pts[i + 1]:
            fail("compact_grid_points must be strictly increasing")

    # Exact f''(u) = P(y) in y = 1/(1 + u^2)
    A_y = [Fraction(0)] * (len(u_coeffs) + 3)
    A_y[0] += c_sh
    A_y[1] -= 2 * c_sh
    for m_i, ck in enumerate(u_coeffs):
        A_y[m_i + 1] += ck
        A_y[m_i + 2] -= ck
    D_y = [Fraction(0)] * (len(A_y) + 2)
    D_y[1] -= 2
    D_y[2] += 4
    for r_i in range(1, len(A_y)):
        Ar = A_y[r_i]
        if Ar == 0:
            continue
        D_y[r_i + 1] += Ar * 2 * r_i * (2 * r_i + 1)
        D_y[r_i + 2] -= Ar * 4 * r_i * (r_i + 1)

    def f_val_lo(u: Fraction) -> Fraction:
        ln_lo, _ = atanh_ln_bounds(1 + u * u, 16)
        y = Fraction(1, 1) / (1 + u * u)
        val = Fraction(0)
        yp = Fraction(1)
        for Ar in A_y:
            val += Ar * yp
            yp *= y
        return floor_rat(ln_lo + val, D_PREC)

    def major_interval(z0: Fraction):
        X = a * z0
        if X == 0:
            S0_lo = S0_hi = Fraction(1, 1) / s
            S1_lo = S1_hi = Fraction(1, 1) / (s + 1)
        elif X <= 10:
            acc0 = Fraction(0)
            acc1 = Fraction(0)
            tk = Fraction(1)
            for k in range(46):
                acc0 += tk / (s + k)
                acc1 += tk / (s + 1 + k)
                tk = tk * (-X) / (k + 1)
            S0_lo, S0_hi = acc0, acc0 + tk / (s + 46)
            S1_lo, S1_hi = acc1, acc1 + tk / (s + 47)
        else:
            rx_lo, rx_hi = root23_bounds(X**3, 10**10)
            Xps_lo, Xps_hi = X * rx_lo, X * rx_hi
            _, eX_hi = exp_neg_bounds(X, 18)
            S0_lo = Gamma_lo / Xps_hi - eX_hi / (X - (s - 1))
            S0_hi = Gamma_hi / Xps_lo
            S1_lo = s * Gamma_lo / (X * Xps_hi) - eX_hi * (1 + s / (X - s)) / X
            S1_hi = s * Gamma_hi / (X * Xps_lo)
        M_lo = B * S0_lo
        M_hi = B * S0_hi
        Mp_lo = B * a * S1_lo
        Mp_hi = B * a * S1_hi
        for rk, fk in zip(rates, fees):
            el, eh = exp_neg_bounds(rk * z0, 16)
            M_lo += fk * el
            M_hi += fk * eh
            Mp_lo += fk * rk * el
            Mp_hi += fk * rk * eh
        return floor_rat(M_lo, D_PREC), ceil_rat(M_hi, D_PREC), floor_rat(Mp_lo, D_PREC), ceil_rat(Mp_hi, D_PREC)

    # Precompute f_val_lo at all grid nodes once, then build affine lower pieces with Bernstein max(f'') sag!
    f_nodes = [f_val_lo(u) for u in pts]
    pcs = []
    for i in range(len(pts) - 1):
        l_u, r_u = pts[i], pts[i + 1]
        d2_ub = poly_bernstein_max(D_y, Fraction(1, 1) / (1 + r_u * r_u), Fraction(1, 1) / (1 + l_u * l_u))
        sag = ceil_rat(d2_ub * (r_u - l_u) * (r_u - l_u) / 8, D_PREC) if d2_ub > 0 else Fraction(0)
        pcs.append((l_u, r_u, f_nodes[i] - sag, f_nodes[i + 1] - sag))

    tan_cache = {}

    def snap_x(xc: Fraction) -> Fraction:
        scale = 256 if xc <= 2 else (64 if xc <= 6 else 32)
        # Exact zero-float half-up rounding to 1/scale
        num = (2 * xc.numerator * scale + xc.denominator) // (2 * xc.denominator)
        return Fraction(num, scale)

    def get_tan(xs: Fraction):
        if xs not in tan_cache:
            z0 = xs * xs
            ml, mh, mpl, mph = major_interval(z0)
            if ml <= 0 or mh <= 0 or mpl <= 0 or mph <= 0:
                fail("major_interval nonpositive")
            c0, _ = atanh_ln_bounds(ml, 16)
            m_lo = floor_rat(-mph / ml, D_TAN)
            m_hi = ceil_rat(-mpl / mh, D_TAN)
            if not (m_lo <= m_hi < 0):
                fail("tangent slopes invalid")
            tan_cache[xs] = (z0, floor_rat(c0, D_TAN), m_lo, m_hi)
        return tan_cache[xs]

    R_q = Fraction(R_cut)
    n_cells = 0
    for i in range(len(pcs)):
        li, ri, yi, zi = pcs[i]
        for j in range(i, len(pcs)):
            lj, rj, yj, zj = pcs[j]
            if li + lj > R_q:
                break
            n_cells += 1
            xc = (li + ri + lj + rj) / 2
            if xc > R_q:
                xc = R_q
            z0, c0, m_lo, m_hi = get_tan(snap_x(xc))
            corners = []
            for u_v, fu in ((li, yi), (ri, zi)):
                for v_v, fv in ((lj, yj), (rj, zj)):
                    if u_v + v_v <= R_q:
                        corners.append((u_v, v_v, fu, fv))
            if ri + rj > R_q:
                for u_v, fu in ((li, yi), (ri, zi)):
                    v_v = R_q - u_v
                    if lj < v_v < rj:
                        corners.append((u_v, v_v, fu, yj + (zj - yj) * (v_v - lj) / (rj - lj)))
                for v_v, fv in ((lj, yj), (rj, zj)):
                    u_v = R_q - v_v
                    if li < u_v < ri:
                        corners.append((u_v, v_v, yi + (zi - yi) * (u_v - li) / (ri - li), fv))
            if len(corners) == 0:
                fail("empty compact cell")
            for u_v, v_v, fu, fv in corners:
                dz = (u_v + v_v) ** 2 - z0
                s_base = -s * (fu + fv) - c0
                if s_base - m_lo * dz > 0 or s_base - m_hi * dz > 0:
                    fail(f"compact cell ({i},{j}) failed double-slope convexity check")

    dw = get_req(cert, "derived_witness", "cert")
    if parse_bounded_int(get_req(dw, "interval_count", "dw"), 1, 2000, "dw.intervals") != len(pcs):
        fail("derived_witness.interval_count mismatch")
    if parse_bounded_int(get_req(dw, "compact_cell_count", "dw"), 1, 2000000, "dw.cells") != n_cells:
        fail("derived_witness.compact_cell_count mismatch")
    if parse_bounded_int(get_req(dw, "tangent_count", "dw"), 1, 2000, "dw.tangents") != len(tan_cache):
        fail("derived_witness.tangent_count mismatch")
    if parse_rat(get_req(dw, "strict_gain_vs_main", "dw"), "dw.gain_main") != sota_main - claimed_ub:
        fail("derived_witness.strict_gain_vs_main mismatch")
    if parse_rat(get_req(dw, "strict_gain_vs_pr1060", "dw"), "dw.gain_pr1060") != sota_pr1060 - claimed_ub:
        fail("derived_witness.strict_gain_vs_pr1060 mismatch")
    if parse_rat(get_req(dw, "strict_gain_vs_pr1105", "dw"), "dw.gain_pr1105") != sota_pr1105 - claimed_ub:
        fail("derived_witness.strict_gain_vs_pr1105 mismatch")

    return {
        "bridge_sha": ub_sha_actual,
        "intervals": len(pcs),
        "cells": n_cells,
        "tangents": len(tan_cache),
        "credit_1": credit_1,
        "plan_J": plan_J,
        "gap_lb": gap_lb,
        "claimed_ub": claimed_ub,
        "sota_main": sota_main,
        "sota_pr1060": sota_pr1060,
        "sota_pr1105": sota_pr1105,
        "gain_main": sota_main - claimed_ub,
        "gain_pr1060": sota_pr1060 - claimed_ub,
        "gain_pr1105": sota_pr1105 - claimed_ub,
    }


def expect_reject(name: str, fn) -> None:
    rejected = False
    try:
        fn()
    except VerificationError:
        rejected = True
    if not rejected:
        fail(f"Negative control {name} FAILED TO REJECT")


def run_negative_controls(base_cert) -> int:
    expect_reject("NC-01_float_literal", lambda: strict_json_loads('{"x": 1.8989}'))
    expect_reject("NC-02_sci_notation", lambda: strict_json_loads('{"x": 1e-6}'))
    expect_reject("NC-03_nan_token", lambda: strict_json_loads('{"x": NaN}'))
    expect_reject("NC-04_nested_dup_key", lambda: strict_json_loads('{"a": {"k": 1, "k": 2}}'))
    expect_reject("NC-05_invalid_unicode", lambda: strict_json_loads('{"s": "\\uZZZZ"}'))
    expect_reject("NC-06_lone_surrogate", lambda: strict_json_loads('{"s": "\\uD800"}'))
    expect_reject("NC-07_non_ascii_digit", lambda: parse_rat("\u0661/2", "nc07"))
    expect_reject("NC-08_superscript_digit", lambda: parse_rat("\u00b2/3", "nc08"))

    c = copy.deepcopy(base_cert); c["unconditional"] = True
    expect_reject("NC-09_forged_unconditional_true", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["upstream_bridge"]["fast_cap"] = "7/1"
    expect_reject("NC-10_forged_bridge_pin", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["parameters"]["fast"] = "7/1"
    expect_reject("NC-11_fast_exceeds_6", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["parameters"]["B"] = "1/10"
    expect_reject("NC-12_sharper_gamma_fail", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["parameters"]["fees"] = ["1/1000000"] * len(c["parameters"]["fees"])
    expect_reject("NC-13_tail_fail", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["parameters"]["toll"] = "-1/10"
    expect_reject("NC-14_toll_fail", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["parameters"]["plan_J"] = "7/1"
    expect_reject("NC-15_fee_fail", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["parameters"]["far_C_tiny"] = "5/1"
    expect_reject("NC-16_far_mobius_fail", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["compact_grid_points"] = ["0/1", "9/1", "18/1"]
    expect_reject("NC-17_compact_cell_fail", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["parameters"]["claimed_ub"] = "1898960/1000000"
    expect_reject("NC-18_unjustified_ub", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["derived_witness"]["compact_cell_count"] = 10**40
    expect_reject("NC-19_huge_int_bounds", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["parameters"]["a"] = "1/10"; c["parameters"]["B"] = "78805/1000000"
    expect_reject("NC-20_broken_credit_min", lambda: verify_cert_obj(c))

    return 20


def main() -> int:
    cert_path = Path(sys.argv[1]) if len(sys.argv) >= 2 else Path(__file__).resolve().parent / "c84b_ub_cert.json"
    try:
        raw_bytes = cert_path.read_bytes()
        cert_sha = hashlib.sha256(raw_bytes).hexdigest()
        text = raw_bytes.decode("utf-8")
        cert = strict_json_loads(text)
        res = verify_cert_obj(cert)
        nc_passed = run_negative_controls(cert)

        print("C_84b UB INDEPENDENT VERIFICATION")
        print(f"CERT_SHA256: {cert_sha}")
        print(f"BRIDGE_PIN_SHA256: {res['bridge_sha']}")
        print("UNCONDITIONAL: false")
        print(f"COMPACT_COVER: intervals={res['intervals']} cells={res['cells']} tangents={res['tangents']}")
        print(f"CREDIT_1_DEC12: {format_decimal_trunc(res['credit_1'], 12)}")
        print(f"PLAN_J_DEC12: {format_decimal_trunc(res['plan_J'], 12)}")
        print(f"GAP_LB_DEC12: {format_decimal_trunc(res['gap_lb'], 12)}")
        print(f"CLAIMED_UB: {res['claimed_ub'].numerator}/{res['claimed_ub'].denominator}")
        print(f"CLAIMED_UB_DEC12: {format_decimal_trunc(res['claimed_ub'], 12)}")
        print(f"SOTA_MAIN_UB: {res['sota_main'].numerator}/{res['sota_main'].denominator}")
        print(f"SOTA_PR1060_UB: {res['sota_pr1060'].numerator}/{res['sota_pr1060'].denominator}")
        print(f"SOTA_PR1105_UB: {res['sota_pr1105'].numerator}/{res['sota_pr1105'].denominator}")
        print(f"GAIN_VS_MAIN: {res['gain_main'].numerator}/{res['gain_main'].denominator}")
        print(f"GAIN_VS_PR1060: {res['gain_pr1060'].numerator}/{res['gain_pr1060'].denominator}")
        print(f"GAIN_VS_PR1105: {res['gain_pr1105'].numerator}/{res['gain_pr1105'].denominator}")
        print(f"NEGATIVE_CONTROLS: {nc_passed}/{nc_passed} REJECTED")
        print("VERDICT: PASS")
        return 0
    except VerificationError as exc:
        print(f"REJECTED: {exc}")
        return 1
    except OSError:
        print("REJECTED: file read error")
        return 1
    except UnicodeDecodeError:
        print("REJECTED: invalid UTF-8 input")
        return 1
    except Exception as exc:
        print(f"REJECTED: unexpected error: {type(exc).__name__}")
        return 1


if __name__ == "__main__":
    sys.exit(main())
