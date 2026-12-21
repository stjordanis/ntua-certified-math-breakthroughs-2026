#!/usr/bin/env python3
"""Independent zero-float verifier (Engine 1: pure Python 3 stdlib) for WR #86 (C_102a UB).

Certifies C_102a = phi_cong(T) <= 99999999841/100000000000 = 1 - 1.59e-9
  < 19999999975115181/20000000000000000 = 0.99999999875575905 (PR #1057, 1.28x larger void)
  < 99999999915790828/100000000000000000 = 0.99999999915790828 ([Xia2026], main, 1.89x larger void).

UNCONDITIONAL = false (imports MIT-licensed [Xia2026] continuous 3D Fubini edge-charging
reduction and spherical-shell wedge/cap relaxation framework; upstream_bridge is canonically
SHA-256 pinned and verified).

ALL numerical, geometric, and optimization stages are independently re-certified from first
principles in 100% ZERO-FLOAT pure-integer fixed-point interval arithmetic (SCALE_BITS = 54,
exact Machin pi, self-certifying isqrt, rigorously outward-rounded half-angle/Taylor atan,
acos, and cos — ZERO IEEE-754 floating-point or libm calls anywhere!):
  - Theorem A: Continuous Fubini edge-charging C_global >= 4.095e-5,
  - Theorem B: 2-Cap spherical theorem delta_infty(inf, 1) >= 41/250 = 0.164,
  - Theorem C1: 2D interval B&B delta_infty(inf, 2) >= 59/1000 = 0.059,
  - Theorem C2: Pure-2D Psi + Ordered-s 2-Radius Dual LP delta_infty(2, 3) >= 7/1250 = 0.0056 (ZERO 4D B&B!),
  - Theorem C3: Pure-2D Psi + Ordered-s 3-Radius Dual LP delta_infty(1, 4) >= 1/500 = 0.0020 (ZERO 4D B&B!),
  - Theorem C4: Ordered-s 4-Radius Dual LP delta_infty(0, 5) >= 39/1000000 = 3.9e-5 (ZERO 4D B&B!),
  - Corollary ([Xia2026] Prop. prop:thmA): b = C_global * delta_infty(0, 5), b / (1 + b) >= 159/10^11 = 1.59e-9.

Zero floats, zero external packages, zero assert statements.
"""
import copy
from fractions import Fraction
import hashlib
from math import isqrt
from pathlib import Path
import sys

MAX_JSON_DEPTH = 128
MAX_INT_DIGITS = 2000
MAX_RAT_LEN = 4096

PINNED_SOTA_SHA256 = "2a64516cdb3056be4e6b5c0cdb2573ff1301d8de063d86b7f221dba82675db22"
PINNED_BRIDGE_SHA256 = "7f2d48a4b9d378280c3bc1738a23ad8b43b5736e570743c374ee9a55e48eb6ef"

SCALE_BITS = 54
ONE = 1 << SCALE_BITS
HALF = ONE >> 1
QUARTER = ONE >> 2
MASK54 = ONE - 1
LIM = 1 << 62  # real range [-256, +256], products fit in signed 128-bit


class VerificationError(Exception):
    pass


def fail(msg: str) -> None:
    raise VerificationError(msg)


def require(cond: bool, msg: str) -> None:
    if not cond:
        fail(msg)


def sha256_self_test() -> None:
    if hashlib.sha256(b"").hexdigest() != "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855":
        fail("SHA-256 NIST vector 1 failed")
    if hashlib.sha256(b"abc").hexdigest() != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad":
        fail("SHA-256 NIST vector 2 failed")
    if hashlib.sha256(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq").hexdigest() != (
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    ):
        fail("SHA-256 NIST vector 3 failed")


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
        items = [canonical_json_str(k) + ":" + canonical_json_str(obj[k]) for k in sorted(obj.keys())]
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


def parse_strict_uint_str(s, label: str, allow_zero: bool) -> int:
    if not isinstance(s, str):
        fail(f"{label}: expected unsigned integer string")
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


# ---------------------------------------------------------------------------
# Pure-Integer Fixed-Point Interval + Transcendental Engine (SCALE_BITS = 54)
# ---------------------------------------------------------------------------
def check_i64(x: int) -> int:
    if x < -LIM or x > LIM:
        fail("fixed-point overflow")
    return x


def shl_i64(x: int, k: int) -> int:
    return check_i64(x << k)


def fl54(x: int) -> int:
    return check_i64(x >> 54)


def ce54(x: int) -> int:
    return check_i64(-((-x) >> 54))


def mul_dn(a: int, b: int) -> int:
    return fl54(a * b)


def mul_up(a: int, b: int) -> int:
    return ce54(a * b)


def div_dn(a: int, b: int) -> int:
    require(b != 0, "division by zero")
    num = a << 54
    if b < 0:
        num = -num
        b = -b
    return check_i64(num // b)


def div_up(a: int, b: int) -> int:
    require(b != 0, "division by zero")
    num = a << 54
    if b < 0:
        num = -num
        b = -b
    return check_i64(-((-num) // b))


def sqrt_dn(a: int) -> int:
    if a <= 0:
        return 0
    x = a << 54
    r = isqrt(x)
    require(r * r <= x < (r + 1) * (r + 1), "isqrt postcondition failed")
    return check_i64(r)


def sqrt_up(a: int) -> int:
    if a <= 0:
        return 0
    x = a << 54
    r = isqrt(x)
    if r * r < x:
        r += 1
    require(r * r >= x, "isqrt ceil postcondition failed")
    return check_i64(r)


def iv_from_rat(r: Fraction):
    num = r.numerator << 54
    den = r.denominator
    return (check_i64(num // den), check_i64(-((-num) // den)))


def iv_add(a, b):
    return (check_i64(a[0] + b[0]), check_i64(a[1] + b[1]))


def iv_sub(a, b):
    return (check_i64(a[0] - b[1]), check_i64(a[1] - b[0]))


def iv_mul(a, b):
    al, ah = a
    bl, bh = b
    p1 = al * bl
    p2 = al * bh
    p3 = ah * bl
    p4 = ah * bh
    mn = p1 if p1 < p2 else p2
    if p3 < mn:
        mn = p3
    if p4 < mn:
        mn = p4
    mx = p1 if p1 > p2 else p2
    if p3 > mx:
        mx = p3
    if p4 > mx:
        mx = p4
    return (fl54(mn), ce54(mx))


def iv_sqr(a):
    al, ah = a
    if al <= 0 <= ah:
        p1 = al * al
        p2 = ah * ah
        return (0, ce54(p1 if p1 >= p2 else p2))
    p1 = al * al
    p2 = ah * ah
    if p1 <= p2:
        l = fl54(p1)
        return (0 if l < 0 else l, ce54(p2))
    l = fl54(p2)
    return (0 if l < 0 else l, ce54(p1))


def iv_div(a, b):
    al, ah = a
    bl, bh = b
    require(bl > 0 or bh < 0, "interval division by zero")
    l1 = div_dn(al, bl)
    l2 = div_dn(al, bh)
    l3 = div_dn(ah, bl)
    l4 = div_dn(ah, bh)
    h1 = div_up(al, bl)
    h2 = div_up(al, bh)
    h3 = div_up(ah, bl)
    h4 = div_up(ah, bh)
    return (min(l1, l2, l3, l4), max(h1, h2, h3, h4))


def iv_sqrt(a):
    return (sqrt_dn(a[0]) if a[0] > 0 else 0, sqrt_up(a[1]) if a[1] > 0 else 0)


# First-principles Machin exact rational pi -> SCALE_BITS=54 enclosure
def _atan_recip_rat(m: int, terms: int):
    s = Fraction(0)
    p = m
    m2 = m * m
    for k in range(terms):
        term = Fraction(1, (2 * k + 1) * p)
        if (k & 1) == 0:
            s += term
        else:
            s -= term
        p *= m2
    return s, s + Fraction(1, (2 * terms + 1) * p)


def _compute_pi_iv():
    a5_lo, a5_hi = _atan_recip_rat(5, 26)
    a239_lo, a239_hi = _atan_recip_rat(239, 10)
    pi_lo_r = 16 * a5_lo - 4 * a239_hi
    pi_hi_r = 16 * a5_hi - 4 * a239_lo
    return (iv_from_rat(pi_lo_r)[0], iv_from_rat(pi_hi_r)[1])


IV_PI = _compute_pi_iv()
IV_HALF_PI = (IV_PI[0] >> 1, (IV_PI[1] + 1) >> 1)
IV_2PI = (IV_PI[0] << 1, IV_PI[1] << 1)
IV_4PI = (IV_PI[0] << 2, IV_PI[1] << 2)


# Exact outward-rounded atan(x) for x >= 0 via 2 half-angle reductions + 10-term alternating Taylor
def atan_nonneg_pt(x_raw: int):
    if x_raw <= 0:
        return (0, 0)
    if x_raw > ONE:
        inv_lo = div_dn(ONE, x_raw)
        inv_hi = div_up(ONE, x_raw)
        a_lo = atan_nonneg_pt(inv_lo)[0]
        a_hi = atan_nonneg_pt(inv_hi)[1]
        return (IV_HALF_PI[0] - a_hi, IV_HALF_PI[1] - a_lo)
    # x_raw in (0, ONE]: apply half-angle u -> u / (1 + sqrt(1 + u^2)) twice
    ul = x_raw
    uh = x_raw
    for _ in range(2):
        sl = sqrt_dn(ONE + ((ul * ul) >> 54))
        sh = sqrt_up(ONE + (-((-(uh * uh)) >> 54)))
        nl = div_dn(ul, ONE + sh)
        nh = div_up(uh, ONE + sl)
        ul = nl
        uh = nh
    # u in [0, 0.20]: alternating series sum_{k=0}^{9} (-1)^k u^{2k+1}/(2k+1), rem in [0, u^21/21]
    u2l = (ul * ul) >> 54
    u2h = -((-(uh * uh)) >> 54)
    tl = ul
    th = uh
    al = ul
    ah = uh
    for k in range(1, 10):
        tl = (tl * u2l) >> 54
        th = -((-(th * u2h)) >> 54)
        d = 2 * k + 1
        ql = tl // d
        qh = -((-th) // d)
        if (k & 1) == 1:
            al -= qh
            ah -= ql
        else:
            al += ql
            ah += qh
    rem_hi = (-((-(th * u2h)) >> 54)) // 21 + 1
    return (al << 2, (ah + rem_hi) << 2)


def iv_atan_nonneg(a):
    lo = atan_nonneg_pt(a[0])[0] if a[0] > 0 else 0
    hi = atan_nonneg_pt(a[1])[1] if a[1] > 0 else 0
    return (lo, hi)


# Exact outward-rounded acos(x) for x in [-1, 1]:
#   x >= 0: acos(x) = 2 * atan(sqrt(1 - x^2) / (1 + x))
#   x < 0:  acos(x) = pi - acos(-x)
def acos_pt(x_raw: int):
    if x_raw >= ONE:
        return (0, 0)
    if x_raw <= -ONE:
        return IV_PI
    if x_raw < 0:
        pos = acos_pt(-x_raw)
        return iv_sub(IV_PI, pos)
    # x_raw in [0, ONE)
    omx2_lo = ONE - ce54(x_raw * x_raw)
    omx2_hi = ONE - fl54(x_raw * x_raw)
    if omx2_lo < 0:
        omx2_lo = 0
    num = (sqrt_dn(omx2_lo), sqrt_up(omx2_hi))
    den = ONE + x_raw
    t_lo = div_dn(num[0], den)
    t_hi = div_up(num[1], den)
    a_lo = atan_nonneg_pt(t_lo)[0]
    a_hi = atan_nonneg_pt(t_hi)[1]
    lo = a_lo << 1
    hi = a_hi << 1
    if lo < 0:
        lo = 0
    if hi > IV_PI[1]:
        hi = IV_PI[1]
    return (lo, hi)


def iv_acos(a):
    cl = -ONE if a[0] < -ONE else (ONE if a[0] > ONE else a[0])
    ch = -ONE if a[1] < -ONE else (ONE if a[1] > ONE else a[1])
    lo = acos_pt(ch)[0]
    hi = acos_pt(cl)[1]
    return (lo, hi)


# Exact outward-rounded cos(x) for x in [0, pi]:
#   x <= pi/2: y = x/4 in [0, pi/8 < 0.40], 8-term alternating Taylor + 2 double-angle steps
#   x > pi/2:  cos(x) = -cos(pi - x)
COS_FACT = (1, 2, 24, 720, 40320, 3628800, 479001600, 87178291200)
FACT_16 = 20922789888000


def cos_0_halfpi_pt(x_raw: int):
    if x_raw <= 0:
        return (ONE, ONE)
    # y = x / 4 exact interval
    y_lo = x_raw >> 2
    y_hi = (x_raw + 3) >> 2
    y2 = iv_sqr((y_lo, y_hi))
    p = (ONE, ONE)
    acc = (ONE, ONE)
    for k in range(1, 8):
        p = iv_mul(p, y2)
        f = COS_FACT[k]
        q = (p[0] // f, -((-p[1]) // f))
        if (k & 1) == 1:
            acc = iv_sub(acc, q)
        else:
            acc = iv_add(acc, q)
    # Positive remainder <= y^16 / 16!
    p16_hi = ce54(p[1] * y2[1])
    rem_hi = p16_hi // FACT_16 + 1
    c = (acc[0], check_i64(acc[1] + rem_hi))
    # Double angle twice: c <- 2 c^2 - 1
    for _ in range(2):
        c2 = iv_sqr(c)
        c = ((c2[0] << 1) - ONE, (c2[1] << 1) - ONE)
    lo = -ONE if c[0] < -ONE else c[0]
    hi = ONE if c[1] > ONE else c[1]
    return (lo, hi)


def iv_cos_0_pi(a):
    # cos is strictly decreasing on [0, pi]
    require(a[0] >= 0 and a[1] <= IV_PI[1] + ONE, "cos argument out of [0, pi]")
    def pt(x: int):
        if x <= 0:
            return (ONE, ONE)
        if x >= IV_PI[1]:
            return (-ONE, -ONE)
        if x <= IV_HALF_PI[0]:
            return cos_0_halfpi_pt(x)
        if x >= IV_HALF_PI[1]:
            d = iv_sub(IV_PI, (x, x))
            if d[0] < 0:
                d = (0, d[1])
            c_lo = cos_0_halfpi_pt(d[1])[0]
            c_hi = cos_0_halfpi_pt(d[0])[1]
            return (-c_hi, -c_lo)
        # straddles pi/2
        return (-abs(x - IV_HALF_PI[0]) - 4, abs(IV_HALF_PI[1] - x) + 4)

    lo = pt(a[1])[0]
    hi = pt(a[0])[1]
    return (lo if lo >= -ONE else -ONE, hi if hi <= ONE else ONE)


# Tetrahedral dihedral constants (100% derived from exact integer 1/3, sqrt(8)/3, pi!)
IV_COS = (div_dn(ONE, 3 * ONE), div_up(ONE, 3 * ONE))
IV_SIN = iv_div(iv_sqrt((8 * ONE, 8 * ONE)), (3 * ONE, 3 * ONE))
IV_THETA = iv_acos(IV_COS)
IV_ALPHA = iv_div(IV_THETA, IV_2PI)
IV_PSI = iv_sub(IV_PI, IV_THETA)
IV_LIM2C = iv_sub(IV_PI, (IV_THETA[0] >> 1, (IV_THETA[1] + 1) >> 1))
IV_2PI_M_PSI = iv_sub(IV_2PI, IV_PSI)


# ---------------------------------------------------------------------------
# Spherical Cap & Dihedral Wedge Exact Outward-Rounded Area/Volume Oracles
# ---------------------------------------------------------------------------
def iv_Acap_pt(d_raw: int):
    if d_raw >= ONE:
        return (0, 0)
    if d_raw <= -ONE:
        return (ONE, ONE)
    v = ONE - d_raw
    return (v >> 1, (v + 1) >> 1)


def iv_Vcap_pt(d_raw: int):
    if d_raw >= ONE:
        return (0, 0)
    if d_raw <= -ONE:
        return (ONE, ONE)
    # 1/2 - 3/4 d + 1/4 d^3 = (2 - 3d + d^3) / 4
    d2 = iv_sqr((d_raw, d_raw))
    d3 = iv_mul((d_raw, d_raw), d2)
    num_lo = (2 * ONE) - (3 * d_raw) + d3[0]
    num_hi = (2 * ONE) - (3 * d_raw) + d3[1]
    lo = num_lo >> 2
    hi = (num_hi + 3) >> 2
    return (0 if lo < 0 else lo, ONE if hi > ONE else hi)


def iv_AV_wedge_point(d1_raw: int, d2_raw: int):
    if d1_raw >= ONE or d2_raw >= ONE:
        return (0, 0), (0, 0)
    if d1_raw <= -ONE and d2_raw <= -ONE:
        return (ONE, ONE), (ONE, ONE)
    if d1_raw <= -ONE:
        return iv_Acap_pt(d2_raw), iv_Vcap_pt(d2_raw)
    if d2_raw <= -ONE:
        return iv_Acap_pt(d1_raw), iv_Vcap_pt(d1_raw)

    d1 = (d1_raw, d1_raw)
    d2 = (d2_raw, d2_raw)
    a1 = acos_pt(d1_raw)
    a2 = acos_pt(d2_raw)
    sum_a = (a1[0] + a2[0], a1[1] + a2[1])
    diff12 = (a1[0] - a2[1], a1[1] - a2[0])
    diff21 = (a2[0] - a1[1], a2[1] - a1[0])

    if sum_a[1] <= IV_PSI[0]:
        return (0, 0), (0, 0)
    if diff12[0] >= IV_PSI[1]:
        return iv_Acap_pt(d2_raw), iv_Vcap_pt(d2_raw)
    if diff21[0] >= IV_PSI[1]:
        return iv_Acap_pt(d1_raw), iv_Vcap_pt(d1_raw)
    if sum_a[0] >= IV_2PI_M_PSI[1]:
        ac1 = iv_Acap_pt(d1_raw)
        ac2 = iv_Acap_pt(d2_raw)
        vc1 = iv_Vcap_pt(d1_raw)
        vc2 = iv_Vcap_pt(d2_raw)
        ao = (max(0, ac1[0] + ac2[0] - ONE), min(ONE, ac1[1] + ac2[1] - ONE))
        vo = (max(0, vc1[0] + vc2[0] - ONE), min(ONE, vc1[1] + vc2[1] - ONE))
        return (ao[0], max(ao[0], ao[1])), (vo[0], max(vo[0], vo[1]))

    xe1 = iv_div(iv_add(d2, iv_mul(d1, IV_COS)), IV_SIN)
    xe2 = iv_div(iv_add(d1, iv_mul(d2, IV_COS)), IV_SIN)
    om1 = iv_sub((ONE, ONE), iv_sqr(d1))
    om2 = iv_sub((ONE, ONE), iv_sqr(d2))
    R1 = iv_sqrt(om1)
    R2 = iv_sqrt(om2)
    re2 = iv_add(iv_sqr(d1), iv_sqr(xe1))
    ze = iv_sqrt(iv_sub((ONE, ONE), re2))

    eps_r = ONE >> 38  # ~3.6e-12
    if R1[0] <= eps_r or R2[0] <= eps_r:
        ac1 = iv_Acap_pt(d1_raw)
        ac2 = iv_Acap_pt(d2_raw)
        vc1 = iv_Vcap_pt(d1_raw)
        vc2 = iv_Vcap_pt(d2_raw)
        ao = (max(0, ac1[0] + ac2[0] - ONE), min(ac1[1], ac2[1]))
        vo = (max(0, vc1[0] + vc2[0] - ONE), min(vc1[1], vc2[1]))
        return ao, vo

    ang1 = iv_acos(iv_div(xe1, R1))
    ang2 = iv_acos(iv_div(xe2, R2))
    phi_c = iv_acos(iv_div(iv_add(IV_COS, iv_mul(d1, d2)), iv_mul(R1, R2)))

    t1 = iv_mul(d1, ang1)
    t2 = iv_mul(d2, ang2)
    sig = iv_sub(iv_sub((phi_c[0] << 1, phi_c[1] << 1), (t1[0] << 1, t1[1] << 1)), (t2[0] << 1, t2[1] << 1))
    F1 = iv_sub(iv_mul(om1, ang1), iv_mul(xe1, ze))
    F2 = iv_sub(iv_mul(om2, ang2), iv_mul(xe2, ze))
    vol3 = iv_sub(iv_sub(sig, iv_mul(d1, F1)), iv_mul(d2, F2))

    A_out = iv_div(sig, IV_4PI)
    V_out = iv_div(vol3, IV_4PI)
    A_out = (max(0, A_out[0]), min(ONE, A_out[1]))
    V_out = (max(0, V_out[0]), min(ONE, V_out[1]))
    if A_out[0] > A_out[1]:
        A_out = (A_out[1], A_out[1])
    if V_out[0] > V_out[1]:
        V_out = (V_out[1], V_out[1])

    if re2[1] >= ONE:
        if sum_a[0] <= IV_PSI[1]:
            A_out = (0, A_out[1])
            V_out = (0, V_out[1])
        if diff12[1] >= IV_PSI[0]:
            ac = iv_Acap_pt(d2_raw)
            vc = iv_Vcap_pt(d2_raw)
            A_out = (min(A_out[0], ac[0]), max(A_out[1], ac[1]))
            V_out = (min(V_out[0], vc[0]), max(V_out[1], vc[1]))
        if diff21[1] >= IV_PSI[0]:
            ac = iv_Acap_pt(d1_raw)
            vc = iv_Vcap_pt(d1_raw)
            A_out = (min(A_out[0], ac[0]), max(A_out[1], ac[1]))
            V_out = (min(V_out[0], vc[0]), max(V_out[1], vc[1]))
        if sum_a[1] >= IV_2PI_M_PSI[0]:
            ac1 = iv_Acap_pt(d1_raw)
            ac2 = iv_Acap_pt(d2_raw)
            vc1 = iv_Vcap_pt(d1_raw)
            vc2 = iv_Vcap_pt(d2_raw)
            al = max(0, ac1[0] + ac2[0] - ONE)
            ah = min(ONE, ac1[1] + ac2[1] - ONE)
            vl = max(0, vc1[0] + vc2[0] - ONE)
            vh = min(ONE, vc1[1] + vc2[1] - ONE)
            A_out = (min(A_out[0], al), max(A_out[1], ah))
            V_out = (min(V_out[0], vl), max(V_out[1], vh))
    return A_out, V_out


def V_wedge_box_hi(dlo: int, shi: int) -> int:
    return iv_AV_wedge_point(dlo, -shi)[1][1]


def A_wedge_box_lo(dhi: int, slo: int, rho_raw: int) -> int:
    return iv_AV_wedge_point(div_up(dhi, rho_raw), div_up(-slo, rho_raw))[0][0]


def V_cap_hi(dc_lo: int) -> int:
    if dc_lo >= ONE:
        return 0
    if dc_lo <= 0:
        return HALF
    return iv_Vcap_pt(dc_lo)[1]


# ---------------------------------------------------------------------------
# Theorem A: Continuous Fubini Edge-Charging (pure integer SCALE_BITS=54)
# ---------------------------------------------------------------------------
IV_SIN_PA = iv_div((ONE, ONE), iv_sqrt((3 * ONE, 3 * ONE)))
IV_COS_PA = iv_sqrt((div_dn(2 * ONE, 3 * ONE), div_up(2 * ONE, 3 * ONE)))
IV_TAN_PA = iv_div((ONE, ONE), iv_sqrt((2 * ONE, 2 * ONE)))


def iv_atan_ratio(num, den):
    # Exact outward-rounded atan(num / den) for num >= 0, den > 0 without overflowing num / den!
    require(num[0] >= 0 and den[0] > 0, "atan_ratio domain")
    def pt_lo(n_v: int, d_v: int) -> int:
        if n_v <= 0:
            return 0
        if n_v <= d_v:
            return atan_nonneg_pt(div_dn(n_v, d_v))[0]
        return max(0, IV_HALF_PI[0] - atan_nonneg_pt(div_up(d_v, n_v))[1])
    def pt_hi(n_v: int, d_v: int) -> int:
        if n_v <= 0:
            return 0
        if n_v <= d_v:
            return atan_nonneg_pt(div_up(n_v, d_v))[1]
        return IV_HALF_PI[1] - atan_nonneg_pt(div_dn(d_v, n_v))[0]
    return (pt_lo(num[0], den[1]), pt_hi(num[1], den[0]))


def iv_a_min_pt(x_raw: int):
    if x_raw <= 0:
        return IV_ALPHA
    if x_raw >= ONE:
        return (0, 0)
    ix = (x_raw, x_raw)
    s = iv_sqrt(iv_sub((ONE, ONE), iv_sqr(ix)))
    beta = iv_mul((x_raw << 1, x_raw << 1), iv_mul(IV_SIN_PA, iv_atan_ratio(s, iv_mul(ix, IV_COS_PA))))
    th_a = iv_atan_nonneg(iv_mul(IV_TAN_PA, s))
    th = (th_a[0] << 1, th_a[1] << 1)
    num = iv_sub((th[0] << 1, th[1] << 1), (beta[0] << 1, beta[1] << 1))
    res = iv_div(num, IV_4PI)
    return (max(0, res[0]), res[1])


def iv_a_min(r):
    lo = iv_a_min_pt(r[1])[0]
    hi = iv_a_min_pt(r[0])[1]
    return (lo, hi)


def certify_max_chord_per_area(r_in_hi: int, r_out_lo: int, N: int) -> int:
    mx = 0
    for i in range(N):
        h0 = 0 if i == 0 else (r_in_hi * i) // N
        h1 = r_in_hi if (i + 1 == N) else -((-(r_in_hi * (i + 1))) // N)
        rad2 = iv_sub(iv_sqr((r_in_hi, r_in_hi)), iv_sqr((h0, h0)))
        sq = iv_sqrt(rad2)
        num = (shl_i64(sq[0], 1), shl_i64(sq[1], 1))
        den = iv_a_min((div_dn(h1, r_out_lo), div_up(h1, r_out_lo)))
        require(den[0] > 0, "chord-per-area denominator <= 0")
        hi = iv_div(num, den)[1]
        if hi > mx:
            mx = hi
    return mx


def certify_theorem_A(ta_cfg):
    d_r = parse_rat(get_req(ta_cfg, "d", "theorem_a"), "theorem_a.d")
    rv_r = parse_rat(get_req(ta_cfg, "rv", "theorem_a"), "theorem_a.rv")
    g5_r = parse_rat(get_req(ta_cfg, "g5", "theorem_a"), "theorem_a.g5")
    n_bins = parse_bounded_int(get_req(ta_cfg, "chord_n_bins", "theorem_a"), 64, 8192, "theorem_a.chord_n_bins")
    tgt_cg = parse_rat(get_req(ta_cfg, "target_c_global_lb", "theorem_a"), "theorem_a.target_c_global_lb")

    require(Fraction(0) < 2 * rv_r < d_r < Fraction(1, 2), "Theorem A geometry 0 < 2*Rv < d < 1/2 failed")
    iv_d = iv_from_rat(d_r)
    iv_rv = iv_from_rat(rv_r)
    iv_g5 = iv_from_rat(g5_r)

    iv_Rbig = iv_sub(iv_mul(IV_COS_PA, iv_d), iv_rv)
    require(iv_Rbig[0] > iv_rv[1], "Theorem A Rbig <= Rv")
    chk_g5 = iv_add(IV_ALPHA, iv_mul((5 * ONE, 5 * ONE), iv_a_min(iv_g5)))
    require(chk_g5[0] > ONE, "Theorem A alpha + 5*a_min(g5) <= 1")

    iv_omega0 = iv_div(iv_sub((3 * IV_THETA[0], 3 * IV_THETA[1]), IV_PI), IV_4PI)
    m_v_hi = certify_max_chord_per_area(iv_rv[1], iv_Rbig[0], n_bins)
    loss_per_v = iv_mul(iv_sub((ONE, ONE), iv_omega0), (m_v_hi, m_v_hi))
    six_term = iv_mul((6 * ONE, 6 * ONE), iv_sub((ONE, ONE), (shl_i64(iv_d[0], 1), shl_i64(iv_d[1], 1))))
    L_good = iv_sub(six_term, (shl_i64(loss_per_v[0], 2), shl_i64(loss_per_v[1], 2)))
    require(L_good[0] > 0, "Theorem A L_good <= 0")

    sq2_div3 = iv_div(iv_sqrt((2 * ONE, 2 * ONE)), (3 * ONE, 3 * ONE))
    iv_Rprime = iv_mul(sq2_div3, iv_rv)
    iv_rho = iv_mul(iv_g5, iv_Rprime)
    iv_Rx = iv_mul(sq2_div3, iv_sub(iv_rv, iv_rho))
    require(iv_Rx[0] > iv_rho[1], "Theorem A Rx <= rho")
    m_rho_hi = certify_max_chord_per_area(iv_rho[1], iv_Rx[0], n_bins)

    v_t = iv_div(iv_sqrt((2 * ONE, 2 * ONE)), (12 * ONE, 12 * ONE))
    v_ball = iv_mul(iv_div(IV_4PI, (3 * ONE, 3 * ONE)), iv_mul(iv_rho, iv_sqr(iv_rho)))
    C_glob = iv_div(iv_mul(L_good, v_ball), iv_mul((m_rho_hi, m_rho_hi), v_t))
    require(Fraction(C_glob[0], ONE) >= tgt_cg, "Theorem A C_global below target")
    return C_glob[0]


# ---------------------------------------------------------------------------
# Cap Packing Upper Bounds + Theorem B & Theorem C1 (2D B&B)
# ---------------------------------------------------------------------------
def caps_upper_greedy(c_caps: int, S_rem_hi: int, A_max_hi: int) -> int:
    if c_caps == 0 or S_rem_hi <= 0 or A_max_hi <= 0:
        return 0
    if A_max_hi > HALF:
        A_max_hi = HALF
    slope_hi = (3 * A_max_hi) - (mul_dn(A_max_hi, A_max_hi) << 1)
    lin_bound = mul_up(S_rem_hi, slope_hi)
    if c_caps == 1:
        A1 = S_rem_hi if S_rem_hi < A_max_hi else A_max_hi
        d1_lo = ONE - (A1 << 1)
        if d1_lo < 0:
            d1_lo = 0
        vc = V_cap_hi(d1_lo)
        return lin_bound if lin_bound < vc else vc
    if S_rem_hi < 100000 * A_max_hi:
        q = S_rem_hi // A_max_hi
        if c_caps > 0 and q >= c_caps:
            dA_lo = ONE - (A_max_hi << 1)
            if dA_lo < 0:
                dA_lo = 0
            b = c_caps * V_cap_hi(dA_lo)
            return lin_bound if lin_bound < b else b
        r_hi = S_rem_hi - q * A_max_hi
        if r_hi < 0:
            r_hi = 0
        if r_hi <= A_max_hi:
            dA_lo = ONE - (A_max_hi << 1)
            if dA_lo < 0:
                dA_lo = 0
            vA = V_cap_hi(dA_lo)
            dr_lo = ONE - (r_hi << 1)
            if dr_lo < 0:
                dr_lo = 0
            vr = V_cap_hi(dr_lo) if r_hi > 0 else 0
            b = q * vA + vr
            return lin_bound if lin_bound < b else b
    return lin_bound


def caps_upper_tight(c_caps: int, S_rem_hi: int, A_max_hi: int, NB: int) -> int:
    g = caps_upper_greedy(c_caps, S_rem_hi, A_max_hi)
    if c_caps == 0 or c_caps == 1 or S_rem_hi <= A_max_hi:
        return g
    top = A_max_hi if A_max_hi < S_rem_hi else S_rem_hi
    best = 0
    for b in range(NB):
        A1_lo = 0 if b == 0 else (top * b) // NB
        A1_hi = top if (b + 1 == NB) else -((-(top * (b + 1))) // NB)
        d1_lo = ONE - (A1_hi << 1)
        if d1_lo < 0:
            d1_lo = 0
        v1_hi = V_cap_hi(d1_lo)
        rem_hi = S_rem_hi - A1_lo
        if rem_hi < 0:
            rem_hi = 0
        d1_hi = ONE - (A1_lo << 1)
        if d1_hi > ONE:
            d1_hi = ONE
        a1_min = acos_pt(d1_hi)[0]
        a2_hi = IV_LIM2C[1] - a1_min
        if a2_hi < 0:
            a2_hi = 0
        if a2_hi > IV_HALF_PI[1]:
            a2_hi = IV_HALF_PI[1]
        c_lo = iv_cos_0_pi((a2_hi, a2_hi))[0]
        A2_max = ((ONE - c_lo) + 1) >> 1
        if A1_hi < A2_max:
            A2_max = A1_hi
        if A_max_hi < A2_max:
            A2_max = A_max_hi
        c_rem = -1 if c_caps < 0 else (c_caps - 1)
        tot = v1_hi + caps_upper_greedy(c_rem, rem_hi, A2_max)
        if tot > best:
            best = tot
    return g if g < best else best


def certify_theorem_B(tb_cfg):
    d_inf1_r = parse_rat(get_req(tb_cfg, "d_inf1", "theorem_b"), "theorem_b.d_inf1")
    nb = parse_bounded_int(get_req(tb_cfg, "nb_caps", "theorem_b"), 32, 4096, "theorem_b.nb_caps")
    S_rem_hi = ONE - IV_ALPHA[0]
    cap_hi = caps_upper_tight(-1, S_rem_hi, HALF, nb)
    delta_lo = ONE - (IV_ALPHA[1] + cap_hi)
    require(Fraction(delta_lo, ONE) >= d_inf1_r, "Theorem B delta_infty(inf, 1) failed")
    return d_inf1_r, delta_lo


FIXED_RHOS_RAW = tuple(
    iv_from_rat(Fraction(n, 100))[0] for n in (78, 58, 42, 28, 17, 9, 4)
)


def certify_theorem_C1(tc1_cfg, d_inf1_r: Fraction):
    d_inf2_r = parse_rat(get_req(tc1_cfg, "d_inf2", "theorem_c1"), "theorem_c1.d_inf2")
    r_cut_r = parse_rat(get_req(tc1_cfg, "r_cut", "theorem_c1"), "theorem_c1.r_cut")
    require(Fraction(0) < d_inf2_r < d_inf1_r, "C1 d_inf2 out of range")
    require(Fraction(0) < r_cut_r <= Fraction(1), "C1 r_cut out of range")
    require((r_cut_r**3) * d_inf1_r >= d_inf2_r, "C1 induction r_cut^3 * d_inf1 < d_inf2")

    target_V = ONE - iv_from_rat(d_inf2_r)[1]
    r_cut_hi = iv_from_rat(r_cut_r)[1]
    stk = [(0, ONE, -ONE, r_cut_hi, 0)]
    nodes = 0
    eps_rho = ONE >> 14
    while stk:
        dlo, dhi, slo, shi, dep = stk.pop()
        nodes += 1
        require(nodes <= 100000, "C1 node cap exceeded")
        A1_lo = A_wedge_box_lo(dhi, slo, ONE)
        S_rem_hi = ONE - IV_ALPHA[0] - A1_lo
        if S_rem_hi < 0:
            continue
        sumV_hi = IV_ALPHA[1] + V_wedge_box_hi(dlo, shi)
        if sumV_hi + caps_upper_greedy(-1, S_rem_hi, HALF) <= target_V:
            continue

        A_max = HALF if HALF < S_rem_hi else S_rem_hi
        pruned = False
        rhos_try = list(FIXED_RHOS_RAW)
        if eps_rho < slo < ONE:
            rhos_try.append(slo)
        if eps_rho < dhi < ONE:
            rhos_try.append(dhi)
        for rho in rhos_try:
            rem_hi = ONE - IV_ALPHA[0] - A_wedge_box_lo(dhi, slo, rho)
            if rem_hi < 0:
                pruned = True
                break
            if rem_hi < HALF:
                dc_min = mul_dn(rho, max(0, ONE - (rem_hi << 1)))
                ac_hi = ((ONE - dc_min) + 1) >> 1
                if ac_hi < A_max:
                    A_max = ac_hi
        if pruned:
            continue
        if slo > eps_rho and dhi < slo:
            am = acos_pt(div_up(dhi, slo))[0]
            ac_lim = IV_LIM2C[1] - am
            if ac_lim < 0:
                ac_lim = 0
            if ac_lim > IV_HALF_PI[1]:
                ac_lim = IV_HALF_PI[1]
            dc_min = mul_dn(slo, iv_cos_0_pi((ac_lim, ac_lim))[0])
            ac_hi = ((ONE - dc_min) + 1) >> 1
            if ac_hi < A_max:
                A_max = ac_hi
        if sumV_hi + caps_upper_greedy(-1, S_rem_hi, A_max) <= target_V:
            continue
        if sumV_hi + caps_upper_tight(-1, S_rem_hi, A_max, 32) <= target_V:
            continue
        require(dep < 24, "C1 depth cap exceeded")
        if (dhi - dlo) >= (shi - slo):
            mid = (dlo + dhi) >> 1
            stk.append((dlo, mid, slo, shi, dep + 1))
            stk.append((mid, dhi, slo, shi, dep + 1))
        else:
            mid = (slo + shi) >> 1
            stk.append((dlo, dhi, slo, mid, dep + 1))
            stk.append((dlo, dhi, mid, shi, dep + 1))
    return d_inf2_r, nodes


# ---------------------------------------------------------------------------
# Pure-2D Shared-Vertex Psi Profile + Pure-2D Multi-Radius Dual LP Verifiers
# ---------------------------------------------------------------------------
def precompute_av_grid(r_cuts_hi, ND: int, NS: int):
    # Build exact monotonically non-decreasing d_grid (0..ONE) and s_grid (-ONE..max(r_cuts_hi))
    # containing every r_cut in r_cuts_hi exactly, and evaluate iv_AV_wedge_point ONCE per vertex!
    d_pts = [0 if i == 0 else (ONE if i == ND else (ONE * i) // ND) for i in range(ND + 1)]
    r_top = max(r_cuts_hi)
    s_span = r_top + ONE
    s_set = {-ONE, r_top}
    for r_c in r_cuts_hi:
        s_set.add(r_c)
    for j in range(1, NS):
        s_set.add(-ONE + (s_span * j) // NS)
    s_pts = sorted(s_set)
    ns_tot = len(s_pts) - 1
    # Evaluate A_lo[i][j] and V_hi[i][j] at every vertex (d_pts[i], -s_pts[j]) ONCE!
    # Because A(d, -s) is non-increasing in d and non-decreasing in s, on cell [d_i, d_{i+1}] x [s_j, s_{j+1}]:
    #   A_lo(cell) = A_lo[i+1][j],  V_hi(cell) = V_hi[i][j+1]  (100% exact outward enclosure!)
    A_grid = [[0] * (ns_tot + 1) for _ in range(ND + 1)]
    V_grid = [[0] * (ns_tot + 1) for _ in range(ND + 1)]
    for i, dv in enumerate(d_pts):
        row_a = A_grid[i]
        row_v = V_grid[i]
        for j, sv in enumerate(s_pts):
            a_iv, v_iv = iv_AV_wedge_point(dv, -sv)
            row_a[j] = a_iv[0]
            row_v[j] = v_iv[1]
    return d_pts, s_pts, A_grid, V_grid


def build_psi_from_grid(d_pts, s_pts, A_grid, V_grid, r_max_hi: int, dc_hi_raw: int, hA_raw: int, B: int):
    psi = [0] * (B + 1)
    nd = len(d_pts) - 1
    ns = len(s_pts) - 1
    eps_s = ONE >> 28
    for j in range(ns):
        slo = s_pts[j]
        shi = s_pts[j + 1]
        if slo >= r_max_hi:
            break
        d1_min_lo = 0
        if dc_hi_raw >= 0 and slo > dc_hi_raw and slo > eps_s:
            ac_min = acos_pt(div_up(dc_hi_raw, slo))[0]
            aw_hi = IV_LIM2C[1] - ac_min
            if aw_hi < 0:
                aw_hi = 0
            if aw_hi > IV_HALF_PI[1]:
                aw_hi = IV_HALF_PI[1]
            d1_min_lo = mul_dn(slo, iv_cos_0_pi((aw_hi, aw_hi))[0])
        for i in range(nd):
            if d_pts[i + 1] < d1_min_lo:
                continue
            A_lo = A_grid[i + 1][j]
            V_hi = V_grid[i][j + 1]
            k = A_lo // hA_raw
            if k < 0:
                k = 0
            if k <= B and V_hi > psi[k]:
                psi[k] = V_hi
    for k in range(1, B + 1):
        if psi[k - 1] > psi[k]:
            psi[k] = psi[k - 1]
    return psi


def max_conv_psi(a, b):
    n = len(a)
    out = [0] * n
    for k in range(n):
        mx = 0
        for i in range(k + 1):
            s = a[i] + b[k - i]
            if s > mx:
                mx = s
        out[k] = mx
    return out


IV_3Q = (3 * (ONE >> 2), 3 * (ONE >> 2))


def mul_div_dn(a: int, b: int, c: int) -> int:
    require(a >= 0 and b >= 0 and c > 0, "mul_div_dn domain")
    return check_i64((a * b) // c)


def mul_div_up(a: int, b: int, c: int) -> int:
    require(a >= 0 and b >= 0 and c > 0, "mul_div_up domain")
    return check_i64((a * b + c - 1) // c)


def iv_hull(a, b):
    if a is None:
        return b
    return (a[0] if a[0] < b[0] else b[0], a[1] if a[1] > b[1] else b[1])


def iv_clamp_unit(x):
    lo = -ONE if x[0] < -ONE else (ONE if x[0] > ONE else x[0])
    hi = -ONE if x[1] < -ONE else (ONE if x[1] > ONE else x[1])
    return (lo, hi)


def iv_grad_AV_box(u1, u2, need_V: bool):
    # Exact Clarke subdifferential enclosure for (A_wedge, V_wedge) on box u1 x u2.
    # On every smooth branch: dA/du_i = -ang_i / (2*pi), dV/du_i = -3*F_i / (4*pi).
    if u1[0] >= ONE or u2[0] >= ONE or (u1[1] <= -ONE and u2[1] <= -ONE):
        return (0, 0), (0, 0), (0, 0), (0, 0)
    dA1 = None
    dA2 = None
    dV1 = None
    dV2 = None
    if u1[1] >= ONE or u2[1] >= ONE or (u1[0] <= -ONE and u2[0] <= -ONE):
        dA1 = iv_hull(dA1, (0, 0))
        dA2 = iv_hull(dA2, (0, 0))
        if need_V:
            dV1 = iv_hull(dV1, (0, 0))
            dV2 = iv_hull(dV2, (0, 0))
    x1 = iv_clamp_unit(u1)
    x2 = iv_clamp_unit(u2)
    om1_raw = iv_sub((ONE, ONE), iv_sqr(x1))
    om1 = (0 if om1_raw[0] < 0 else om1_raw[0], 0 if om1_raw[1] < 0 else om1_raw[1])
    om2_raw = iv_sub((ONE, ONE), iv_sqr(x2))
    om2 = (0 if om2_raw[0] < 0 else om2_raw[0], 0 if om2_raw[1] < 0 else om2_raw[1])
    cap1_dv = (-mul_up(IV_3Q[1], om1[1]), -mul_dn(IV_3Q[0], om1[0])) if need_V else (0, 0)
    cap2_dv = (-mul_up(IV_3Q[1], om2[1]), -mul_dn(IV_3Q[0], om2[0])) if need_V else (0, 0)

    if u1[0] <= -ONE and u2[1] > -ONE:
        dA1 = iv_hull(dA1, (0, 0))
        dA2 = iv_hull(dA2, (-HALF, -HALF))
        if need_V:
            dV1 = iv_hull(dV1, (0, 0))
            dV2 = iv_hull(dV2, cap2_dv)
    if u2[0] <= -ONE and u1[1] > -ONE:
        dA1 = iv_hull(dA1, (-HALF, -HALF))
        dA2 = iv_hull(dA2, (0, 0))
        if need_V:
            dV1 = iv_hull(dV1, cap1_dv)
            dV2 = iv_hull(dV2, (0, 0))

    if x1[0] < ONE and x2[0] < ONE and x1[1] > -ONE and x2[1] > -ONE:
        a1 = (acos_pt(x1[1])[0], acos_pt(x1[0])[1])
        a2 = (acos_pt(x2[1])[0], acos_pt(x2[0])[1])
        if a1[0] + a2[0] <= IV_PSI[1]:
            dA1 = iv_hull(dA1, (0, 0))
            dA2 = iv_hull(dA2, (0, 0))
            if need_V:
                dV1 = iv_hull(dV1, (0, 0))
                dV2 = iv_hull(dV2, (0, 0))
        if a1[1] - a2[0] >= IV_PSI[0]:
            dA1 = iv_hull(dA1, (0, 0))
            dA2 = iv_hull(dA2, (-HALF, -HALF))
            if need_V:
                dV1 = iv_hull(dV1, (0, 0))
                dV2 = iv_hull(dV2, cap2_dv)
        if a2[1] - a1[0] >= IV_PSI[0]:
            dA1 = iv_hull(dA1, (-HALF, -HALF))
            dA2 = iv_hull(dA2, (0, 0))
            if need_V:
                dV1 = iv_hull(dV1, cap1_dv)
                dV2 = iv_hull(dV2, (0, 0))
        if a1[1] + a2[1] >= IV_2PI_M_PSI[0]:
            dA1 = iv_hull(dA1, (-HALF, -HALF))
            dA2 = iv_hull(dA2, (-HALF, -HALF))
            if need_V:
                dV1 = iv_hull(dV1, cap1_dv)
                dV2 = iv_hull(dV2, cap2_dv)
        if (
            a1[1] + a2[1] > IV_PSI[0]
            and a1[0] - a2[1] < IV_PSI[1]
            and a2[0] - a1[1] < IV_PSI[1]
            and a1[0] + a2[0] < IV_2PI_M_PSI[1]
        ):
            xe1 = iv_div(iv_add(x2, iv_mul(x1, IV_COS)), IV_SIN)
            xe2 = iv_div(iv_add(x1, iv_mul(x2, IV_COS)), IV_SIN)
            R1 = iv_sqrt(om1)
            R2 = iv_sqrt(om2)
            eps_r = ONE >> 38
            if R1[0] > eps_r:
                q1 = iv_clamp_unit(iv_div(xe1, R1))
                ang1 = (acos_pt(q1[1])[0], acos_pt(q1[0])[1])
            else:
                ang1 = (0, IV_PI[1])
            if R2[0] > eps_r:
                q2 = iv_clamp_unit(iv_div(xe2, R2))
                ang2 = (acos_pt(q2[1])[0], acos_pt(q2[0])[1])
            else:
                ang2 = (0, IV_PI[1])
            gA1 = iv_div((-ang1[1], -ang1[0]), IV_2PI)
            gA2 = iv_div((-ang2[1], -ang2[0]), IV_2PI)
            dA1 = iv_hull(dA1, (-HALF if gA1[0] < -HALF else gA1[0], 0 if gA1[1] > 0 else gA1[1]))
            dA2 = iv_hull(dA2, (-HALF if gA2[0] < -HALF else gA2[0], 0 if gA2[1] > 0 else gA2[1]))
            if need_V:
                ze2 = iv_sub(om1, iv_sqr(xe1))
                ze = iv_sqrt((0 if ze2[0] < 0 else ze2[0], 0 if ze2[1] < 0 else ze2[1]))
                F1 = iv_sub(iv_mul(om1, ang1), iv_mul(xe1, ze))
                F2 = iv_sub(iv_mul(om2, ang2), iv_mul(xe2, ze))
                F1_cap = mul_up(IV_PI[1], om1[1])
                F2_cap = mul_up(IV_PI[1], om2[1])
                F1 = (0 if F1[0] < 0 else F1[0], F1_cap if F1[1] > F1_cap else (0 if F1[1] < 0 else F1[1]))
                F2 = (0 if F2[0] < 0 else F2[0], F2_cap if F2[1] > F2_cap else (0 if F2[1] < 0 else F2[1]))
                dV1 = iv_hull(dV1, iv_div((-3 * F1[1], -3 * F1[0]), IV_4PI))
                dV2 = iv_hull(dV2, iv_div((-3 * F2[1], -3 * F2[0]), IV_4PI))
    return (
        (0, 0) if dA1 is None else dA1,
        (0, 0) if dA2 is None else dA2,
        (0, 0) if dV1 is None else dV1,
        (0, 0) if dV2 is None else dV2,
    )


def clamp_div_dn_unit(num: int, den: int) -> int:
    if num >= den:
        return ONE
    if num <= -den:
        return -ONE
    return div_dn(num, den)


def clamp_div_up_unit(num: int, den: int) -> int:
    if num >= den:
        return ONE
    if num <= -den:
        return -ONE
    return div_up(num, den)


def certify_2d_dual_Mw(r_max_hi: int, rhos_iv, lams_lo, lams_hi, target_Mw_raw: int, dc_hi_raw: int) -> int:
    M = len(rhos_iv)
    stk = [(0, ONE, -ONE, r_max_hi, 0)]
    nodes = 0
    eps_s = ONE >> 28
    while stk:
        dlo, dhi, slo, shi, dep = stk.pop()
        nodes += 1
        require(nodes <= 250000, "2D dual LP node cap exceeded")
        if dc_hi_raw >= 0 and slo > dc_hi_raw and slo > eps_s:
            ac_min = acos_pt(div_up(dc_hi_raw, slo))[0]
            aw_hi = IV_LIM2C[1] - ac_min
            if aw_hi < 0:
                aw_hi = 0
            if aw_hi > IV_HALF_PI[1]:
                aw_hi = IV_HALF_PI[1]
            d1_min_lo = mul_dn(slo, iv_cos_0_pi((aw_hi, aw_hi))[0])
            if dhi < d1_min_lo:
                continue
        V_hi = V_wedge_box_hi(dlo, shi)
        sum_lo = 0
        for k in range(M):
            r_lo, r_hi = rhos_iv[k]
            u1_hi = clamp_div_up_unit(dhi, r_lo)
            u2_hi = clamp_div_up_unit(-slo, r_lo) if (-slo) >= 0 else clamp_div_up_unit(-slo, r_hi)
            a_lo = iv_AV_wedge_point(u1_hi, u2_hi)[0][0]
            sum_lo += mul_dn(lams_lo[k], a_lo)
        if V_hi - sum_lo <= target_Mw_raw:
            continue
        if dep >= 4:
            dc = (dlo + dhi) >> 1
            sc = (slo + shi) >> 1
            hd = dhi - dc
            hs = shi - sc
            Fc_V = V_wedge_box_hi(dc, sc)
            Fc_A = 0
            _, _, gVd, gV2 = iv_grad_AV_box((dlo, dhi), (-shi, -slo), True)
            gd_lo, gd_hi = gVd[0], gVd[1]
            gs_lo, gs_hi = -gV2[1], -gV2[0]
            for k in range(M):
                r_lo, r_hi = rhos_iv[k]
                u1c = clamp_div_up_unit(dc, r_lo)
                u2c = clamp_div_up_unit(-sc, r_lo) if (-sc) >= 0 else clamp_div_up_unit(-sc, r_hi)
                Fc_A += mul_dn(lams_lo[k], iv_AV_wedge_point(u1c, u2c)[0][0])
                u1b = (clamp_div_dn_unit(dlo, r_hi), clamp_div_up_unit(dhi, r_lo))
                u2_lo = clamp_div_dn_unit(-shi, r_lo) if (-shi) < 0 else clamp_div_dn_unit(-shi, r_hi)
                u2_hi = clamp_div_up_unit(-slo, r_lo) if (-slo) >= 0 else clamp_div_up_unit(-slo, r_hi)
                gA1, gA2, _, _ = iv_grad_AV_box(u1b, (u2_lo, u2_hi), False)
                # -(lam/rho)*gA1 >= 0 contributes to dF/dd; +(lam/rho)*gA2 <= 0 contributes to dF/ds
                gd_lo += mul_div_dn(lams_lo[k], -gA1[1], r_hi)
                gd_hi += mul_div_up(lams_hi[k], -gA1[0], r_lo)
                gs_lo -= mul_div_up(lams_hi[k], -gA2[0], r_lo)
                gs_hi -= mul_div_dn(lams_lo[k], -gA2[1], r_hi)
            mgd = (-gd_lo) if (-gd_lo) > gd_hi else gd_hi
            if mgd < 0:
                mgd = -mgd
            mgs = (-gs_lo) if (-gs_lo) > gs_hi else gs_hi
            if mgs < 0:
                mgs = -mgs
            mgd = check_i64(mgd)
            mgs = check_i64(mgs)
            if (Fc_V - Fc_A) + mul_up(mgd, hd) + mul_up(mgs, hs) <= target_Mw_raw:
                continue
        require(dep < 32, "2D dual LP certification failed")
        if (dhi - dlo) >= (shi - slo):
            mid = (dlo + dhi) >> 1
            stk.append((dlo, mid, slo, shi, dep + 1))
            stk.append((mid, dhi, slo, shi, dep + 1))
        else:
            mid = (slo + shi) >> 1
            stk.append((dlo, dhi, slo, mid, dep + 1))
            stk.append((dlo, dhi, mid, shi, dep + 1))
    return nodes


def certify_1d_cap_Mc(dc_lo: int, dc_hi: int, rhos_iv, lams_lo, N: int = 256) -> int:
    M = len(rhos_iv)
    mx = -LIM
    span = dc_hi - dc_lo
    for i in range(N):
        a = dc_lo if i == 0 else dc_lo + (span * i) // N
        b = dc_hi if (i + 1 == N) else min(dc_hi, dc_lo - ((-span * (i + 1)) // N))
        vc_hi = V_cap_hi(a)
        sum_lo = 0
        for k in range(M):
            u_hi = div_up(b, rhos_iv[k][0])
            ac_lo = 0 if u_hi >= ONE else iv_Acap_pt(u_hi)[0]
            sum_lo += mul_dn(lams_lo[k], ac_lo)
        val = check_i64(vc_hi - sum_lo)
        if val > mx:
            mx = val
    return mx


def certify_2d_caps_Mc(d1_lo: int, d1_hi: int, rhos_iv, lams_lo, N1: int = 48, N2: int = 128) -> int:
    # Max over d1 in [d1_lo, d1_hi], d2 in [d1, 1] with acos(d1)+acos(d2) <= LIM2C of
    #   (Vcap(d1) + Vcap(d2)) - sum_k lam_k (Acap(d1/rho_k) + Acap(d2/rho_k))
    # Notice it SEPARATES as f(d1) + f(d2), EXCEPT for the constraint d2 >= max(d1, cos(min(pi/2, max(0, LIM2C - acos(d1)))))!
    M = len(rhos_iv)
    mx = -LIM
    span1 = d1_hi - d1_lo
    for i in range(N1):
        a1 = d1_lo if i == 0 else d1_lo + (span1 * i) // N1
        b1 = d1_hi if (i + 1 == N1) else min(d1_hi, d1_lo - ((-span1 * (i + 1)) // N1))
        # Lower bound on d2 for ANY d1 in [a1, b1]:
        ang1_min = acos_pt(b1)[0]
        ang2_max = IV_LIM2C[1] - ang1_min
        if ang2_max < 0:
            continue
        d2_lb = 0 if ang2_max >= IV_HALF_PI[0] else iv_cos_0_pi((ang2_max, ang2_max))[0]
        if a1 > d2_lb:
            d2_lb = a1
        if d2_lb > ONE:
            continue
        f1_hi = V_cap_hi(a1)
        s1_lo = 0
        for k in range(M):
            u_hi = div_up(b1, rhos_iv[k][0])
            ac_lo = 0 if u_hi >= ONE else iv_Acap_pt(u_hi)[0]
            s1_lo += mul_dn(lams_lo[k], ac_lo)
        val1 = check_i64(f1_hi - s1_lo)
        f2_max = certify_1d_cap_Mc(d2_lb, ONE, rhos_iv, lams_lo, N2)
        tot = check_i64(val1 + f2_max)
        if tot > mx:
            mx = tot
    return mx


def parse_dual_weights(bin_obj, expected_w: int, ctx: str):
    raw_rhos = get_req(bin_obj, "rhos", ctx)
    raw_lams = get_req(bin_obj, "lams", ctx)
    raw_mws = get_req(bin_obj, "mw_targets", ctx)
    require(
        isinstance(raw_rhos, list) and isinstance(raw_lams, list) and len(raw_rhos) == len(raw_lams) and 1 <= len(raw_rhos) <= 64,
        f"{ctx}: rhos/lams",
    )
    require(isinstance(raw_mws, list) and len(raw_mws) == expected_w, f"{ctx}: mw_targets len")
    rhos_iv = []
    lams_lo = []
    lams_hi = []
    sum_lam_hi = 0
    for k in range(len(raw_rhos)):
        rr = parse_rat(raw_rhos[k], f"{ctx}.rho[{k}]")
        lr = parse_rat(raw_lams[k], f"{ctx}.lam[{k}]")
        require(Fraction(1, 1000) <= rr <= Fraction(1), f"{ctx}.rho out of [1/1000,1]")
        require(Fraction(0) <= lr <= Fraction(100), f"{ctx}.lam out of [0,100]")
        rhos_iv.append(iv_from_rat(rr))
        li = iv_from_rat(lr)
        lams_lo.append(li[0])
        lams_hi.append(li[1])
        sum_lam_hi = check_i64(sum_lam_hi + li[1])
    mw_targets = []
    for i in range(expected_w):
        mr = parse_rat(raw_mws[i], f"{ctx}.mw[{i}]")
        require(Fraction(-10) <= mr <= Fraction(10), f"{ctx}.mw[{i}] out of [-10,10]")
        mw_targets.append(iv_from_rat(mr)[1])
    return rhos_iv, lams_lo, lams_hi, sum_lam_hi, mw_targets


def certify_theorem_C2_23(cfg, d_inf2_r: Fraction, d_inf1_r: Fraction):
    d_23_r = parse_rat(get_req(cfg, "d_23", "c2_23"), "c2_23.d_23")
    r_raw = get_req(cfg, "r_vec", "c2_23")
    require(isinstance(r_raw, list) and len(r_raw) == 2, "c2_23.r_vec len 2")
    r1_r = parse_rat(r_raw[0], "c2_23.r[0]")
    r2_r = parse_rat(r_raw[1], "c2_23.r[1]")
    require(Fraction(0) < r2_r <= r1_r <= Fraction(1), "c2_23 r ordering")
    require((r1_r**3) * d_inf2_r >= d_23_r, "c2_23 r1^3 * d_inf2 < d_23")
    require((r2_r**3) * d_inf1_r >= d_23_r, "c2_23 r2^3 * d_inf1 < d_23")

    dc_sw_r = parse_rat(get_req(cfg, "dc_switch", "c2_23"), "c2_23.dc_switch")
    blocks_raw = get_req(cfg, "psi_blocks", "c2_23")
    require(isinstance(blocks_raw, list) and len(blocks_raw) >= 2, "c2_23.psi_blocks")
    blocks_r = [parse_rat(s, f"c2_23.psi_blocks[{i}]") for i, s in enumerate(blocks_raw)]
    require(blocks_r[0] == Fraction(0) and blocks_r[-1] == dc_sw_r, "c2_23 psi_blocks endpoints")
    for i in range(len(blocks_r) - 1):
        require(blocks_r[i] < blocks_r[i + 1], "c2_23 psi_blocks strictly increasing")

    sub_d1 = parse_bounded_int(get_req(cfg, "psi_sub_d1", "c2_23"), 4, 64, "c2_23.psi_sub_d1")
    n_d2 = parse_bounded_int(get_req(cfg, "psi_n_d2", "c2_23"), 10, 200, "c2_23.psi_n_d2")
    nd = parse_bounded_int(get_req(cfg, "psi_nd", "c2_23"), 40, 400, "c2_23.psi_nd")
    ns = parse_bounded_int(get_req(cfg, "psi_ns", "c2_23"), 40, 400, "c2_23.psi_ns")
    hA_r = parse_rat(get_req(cfg, "psi_h_area", "c2_23"), "c2_23.psi_h_area")
    require(Fraction(0) < hA_r <= Fraction(1, 100), "c2_23.psi_h_area")
    hA_raw = iv_from_rat(hA_r)[0]

    r1_hi = iv_from_rat(r1_r)[1]
    r2_hi = iv_from_rat(r2_r)[1]
    d23_hi = iv_from_rat(d_23_r)[1]
    B_max = (ONE - IV_ALPHA[0]) // hA_raw + 1

    # Part 1: Pure-2D Shared-Vertex Psi on [0, dc_switch]
    d_pts, s_pts, A_grid, V_grid = precompute_av_grid([r1_hi, r2_hi], nd, ns)
    for bi in range(len(blocks_r) - 1):
        ba_r, bb_r = blocks_r[bi], blocks_r[bi + 1]
        bb_hi = iv_from_rat(bb_r)[1]
        p1 = build_psi_from_grid(d_pts, s_pts, A_grid, V_grid, r1_hi, bb_hi, hA_raw, B_max)
        p2 = build_psi_from_grid(d_pts, s_pts, A_grid, V_grid, r2_hi, bb_hi, hA_raw, B_max)
        conv = max_conv_psi(p1, p2)
        for s_i in range(sub_d1):
            d1a = iv_from_rat(ba_r + (bb_r - ba_r) * s_i / sub_d1)[0]
            d1b = iv_from_rat(ba_r + (bb_r - ba_r) * (s_i + 1) / sub_d1)[1]
            ang1_min = acos_pt(d1b)[0]
            ang2_max = IV_LIM2C[1] - ang1_min
            if ang2_max < 0:
                continue
            d2_lb = 0 if ang2_max >= IV_HALF_PI[0] else iv_cos_0_pi((ang2_max, ang2_max))[0]
            if d1a > d2_lb:
                d2_lb = d1a
            span2 = ONE - d2_lb
            ac1_lo = iv_Acap_pt(d1b)[0]
            vc1_hi = V_cap_hi(d1a)
            for j in range(n_d2):
                d2a = d2_lb if j == 0 else d2_lb + (span2 * j) // n_d2
                d2b = ONE if (j + 1 == n_d2) else min(ONE, d2_lb - ((-span2 * (j + 1)) // n_d2))
                s_rem_hi = ONE - IV_ALPHA[0] - ac1_lo - iv_Acap_pt(d2b)[0]
                if s_rem_hi < 0:
                    continue
                k_idx = s_rem_hi // hA_raw
                if k_idx > B_max:
                    k_idx = B_max
                tot_hi = IV_ALPHA[1] + vc1_hi + V_cap_hi(d2a) + conv[k_idx]
                require(ONE - tot_hi >= d23_hi, "c2_23 Psi check failed")

    # Part 2: Ordered-s 2-Radius Dual LP on [dc_switch, 1]
    dual_bins = get_req(cfg, "dual_bins", "c2_23")
    require(isinstance(dual_bins, list) and len(dual_bins) > 0, "c2_23.dual_bins nonempty")
    cur_lo = dc_sw_r
    tot_nodes = 0
    for idx_b, bobj in enumerate(dual_bins):
        dlo_r = parse_rat(get_req(bobj, "dc_lo", f"c2_23.bin[{idx_b}]"), f"c2_23.bin[{idx_b}].dc_lo")
        dhi_r = parse_rat(get_req(bobj, "dc_hi", f"c2_23.bin[{idx_b}]"), f"c2_23.bin[{idx_b}].dc_hi")
        require(dlo_r == cur_lo and dlo_r < dhi_r <= Fraction(1), f"c2_23.bin[{idx_b}] non-contiguous")
        cur_lo = dhi_r
        rhos_iv, lams_lo, lams_hi, sum_lam_hi, mw_tgts = parse_dual_weights(bobj, 2, f"c2_23.bin[{idx_b}]")
        dlo_raw = iv_from_rat(dlo_r)[0]
        dhi_raw = iv_from_rat(dhi_r)[1]
        mc_hi = certify_2d_caps_Mc(dlo_raw, dhi_raw, rhos_iv, lams_lo)
        tot_nodes += certify_2d_dual_Mw(r1_hi, rhos_iv, lams_lo, lams_hi, mw_tgts[0], dhi_raw)
        tot_nodes += certify_2d_dual_Mw(r2_hi, rhos_iv, lams_lo, lams_hi, mw_tgts[1], dhi_raw)
        obj_hi = check_i64(mul_up(sum_lam_hi, ONE - IV_ALPHA[0]) + mc_hi + mw_tgts[0] + mw_tgts[1])
        delta_lo = check_i64(ONE - IV_ALPHA[1] - obj_hi)
        require(delta_lo >= d23_hi, f"c2_23 Dual bin {idx_b} below d_23")
    require(cur_lo == Fraction(1), "c2_23 dual_bins do not reach 1")
    return d_23_r, tot_nodes


def certify_theorem_C3_14(cfg, d_23_r: Fraction, d_inf2_r: Fraction, d_inf1_r: Fraction):
    d_14_r = parse_rat(get_req(cfg, "d_14", "c3_14"), "c3_14.d_14")
    r_raw = get_req(cfg, "r_vec", "c3_14")
    require(isinstance(r_raw, list) and len(r_raw) == 3, "c3_14.r_vec len 3")
    r_r = [parse_rat(r_raw[i], f"c3_14.r[{i}]") for i in range(3)]
    require(Fraction(0) < r_r[2] <= r_r[1] <= r_r[0] <= Fraction(1), "c3_14 r ordering")
    require((r_r[0]**3) * d_23_r >= d_14_r, "c3_14 r0^3 * d_23 < d_14")
    require((r_r[1]**3) * d_inf2_r >= d_14_r, "c3_14 r1^3 * d_inf2 < d_14")
    require((r_r[2]**3) * d_inf1_r >= d_14_r, "c3_14 r2^3 * d_inf1 < d_14")

    dc_sw_r = parse_rat(get_req(cfg, "dc_switch", "c3_14"), "c3_14.dc_switch")
    blocks_raw = get_req(cfg, "psi_blocks", "c3_14")
    require(isinstance(blocks_raw, list) and len(blocks_raw) >= 2, "c3_14.psi_blocks")
    blocks_r = [parse_rat(s, f"c3_14.psi_blocks[{i}]") for i, s in enumerate(blocks_raw)]
    require(blocks_r[0] == Fraction(0) and blocks_r[-1] == dc_sw_r, "c3_14 psi_blocks endpoints")
    for i in range(len(blocks_r) - 1):
        require(blocks_r[i] < blocks_r[i + 1], "c3_14 psi_blocks strictly increasing")

    sub_d1 = parse_bounded_int(get_req(cfg, "psi_sub_d1", "c3_14"), 4, 64, "c3_14.psi_sub_d1")
    nd = parse_bounded_int(get_req(cfg, "psi_nd", "c3_14"), 40, 400, "c3_14.psi_nd")
    ns = parse_bounded_int(get_req(cfg, "psi_ns", "c3_14"), 40, 400, "c3_14.psi_ns")
    hA_r = parse_rat(get_req(cfg, "psi_h_area", "c3_14"), "c3_14.psi_h_area")
    require(Fraction(0) < hA_r <= Fraction(1, 100), "c3_14.psi_h_area")
    hA_raw = iv_from_rat(hA_r)[0]

    r_hi = [iv_from_rat(x)[1] for x in r_r]
    d14_hi = iv_from_rat(d_14_r)[1]
    B_max = (ONE - IV_ALPHA[0]) // hA_raw + 1

    # Part 1: Pure-2D Shared-Vertex Psi on [0, dc_switch]
    d_pts, s_pts, A_grid, V_grid = precompute_av_grid(r_hi, nd, ns)
    for bi in range(len(blocks_r) - 1):
        ba_r, bb_r = blocks_r[bi], blocks_r[bi + 1]
        bb_hi = iv_from_rat(bb_r)[1]
        p1 = build_psi_from_grid(d_pts, s_pts, A_grid, V_grid, r_hi[0], bb_hi, hA_raw, B_max)
        p2 = build_psi_from_grid(d_pts, s_pts, A_grid, V_grid, r_hi[1], bb_hi, hA_raw, B_max)
        p3 = build_psi_from_grid(d_pts, s_pts, A_grid, V_grid, r_hi[2], bb_hi, hA_raw, B_max)
        conv = max_conv_psi(max_conv_psi(p1, p2), p3)
        for s_i in range(sub_d1):
            d1a = iv_from_rat(ba_r + (bb_r - ba_r) * s_i / sub_d1)[0]
            d1b = iv_from_rat(ba_r + (bb_r - ba_r) * (s_i + 1) / sub_d1)[1]
            s_rem_hi = ONE - IV_ALPHA[0] - iv_Acap_pt(d1b)[0]
            if s_rem_hi < 0:
                continue
            k_idx = s_rem_hi // hA_raw
            if k_idx > B_max:
                k_idx = B_max
            tot_hi = IV_ALPHA[1] + V_cap_hi(d1a) + conv[k_idx]
            require(ONE - tot_hi >= d14_hi, "c3_14 Psi check failed")

    # Part 2: Ordered-s 3-Radius Dual LP on [dc_switch, 1]
    dual_bins = get_req(cfg, "dual_bins", "c3_14")
    require(isinstance(dual_bins, list) and len(dual_bins) > 0, "c3_14.dual_bins nonempty")
    cur_lo = dc_sw_r
    tot_nodes = 0
    for idx_b, bobj in enumerate(dual_bins):
        dlo_r = parse_rat(get_req(bobj, "dc_lo", f"c3_14.bin[{idx_b}]"), f"c3_14.bin[{idx_b}].dc_lo")
        dhi_r = parse_rat(get_req(bobj, "dc_hi", f"c3_14.bin[{idx_b}]"), f"c3_14.bin[{idx_b}].dc_hi")
        require(dlo_r == cur_lo and dlo_r < dhi_r <= Fraction(1), f"c3_14.bin[{idx_b}] non-contiguous")
        cur_lo = dhi_r
        rhos_iv, lams_lo, lams_hi, sum_lam_hi, mw_tgts = parse_dual_weights(bobj, 3, f"c3_14.bin[{idx_b}]")
        dlo_raw = iv_from_rat(dlo_r)[0]
        dhi_raw = iv_from_rat(dhi_r)[1]
        mc_hi = certify_1d_cap_Mc(dlo_raw, dhi_raw, rhos_iv, lams_lo)
        for i in range(3):
            tot_nodes += certify_2d_dual_Mw(r_hi[i], rhos_iv, lams_lo, lams_hi, mw_tgts[i], dhi_raw)
        obj_hi = check_i64(mul_up(sum_lam_hi, ONE - IV_ALPHA[0]) + mc_hi + mw_tgts[0] + mw_tgts[1] + mw_tgts[2])
        delta_lo = check_i64(ONE - IV_ALPHA[1] - obj_hi)
        require(delta_lo >= d14_hi, f"c3_14 Dual bin {idx_b} below d_14")
    require(cur_lo == Fraction(1), "c3_14 dual_bins do not reach 1")
    return d_14_r, tot_nodes


def certify_theorem_C4_05(cfg, d_14_r: Fraction, d_23_r: Fraction, d_inf2_r: Fraction, d_inf1_r: Fraction):
    d_05_r = parse_rat(get_req(cfg, "d_05", "c4_05"), "c4_05.d_05")
    r_raw = get_req(cfg, "r_vec", "c4_05")
    require(isinstance(r_raw, list) and len(r_raw) == 4, "c4_05.r_vec len 4")
    r_r = [parse_rat(r_raw[i], f"c4_05.r[{i}]") for i in range(4)]
    require(Fraction(0) < r_r[3] <= r_r[2] <= r_r[1] <= r_r[0] <= Fraction(1), "c4_05 r ordering")
    children = (d_14_r, d_23_r, d_inf2_r, d_inf1_r)
    for i in range(4):
        require((r_r[i]**3) * children[i] >= d_05_r, f"c4_05 r[{i}]^3 * child < d_05")

    rhos_iv, lams_lo, lams_hi, sum_lam_hi, mw_tgts = parse_dual_weights(cfg, 4, "c4_05")
    r_hi = [iv_from_rat(x)[1] for x in r_r]
    tot_nodes = 0
    for i in range(4):
        tot_nodes += certify_2d_dual_Mw(r_hi[i], rhos_iv, lams_lo, lams_hi, mw_tgts[i], -1)
    obj_hi = check_i64(mul_up(sum_lam_hi, ONE - IV_ALPHA[0]) + mw_tgts[0] + mw_tgts[1] + mw_tgts[2] + mw_tgts[3])
    delta_lo = check_i64(ONE - IV_ALPHA[1] - obj_hi)
    d05_hi = iv_from_rat(d_05_r)[1]
    require(delta_lo >= d05_hi, "c4_05 Dual bound below d_05")
    return d_05_r, delta_lo, tot_nodes


def check_corollary_void(cg_lo: int, d_05_r: Fraction, claimed_void: Fraction) -> Fraction:
    require(cg_lo > 0 and d_05_r > 0, "Corollary requires C_global > 0 and d_05 > 0")
    b_rat = Fraction(cg_lo, ONE) * d_05_r
    cert_void = b_rat / (Fraction(1, 1) + b_rat)
    require(cert_void >= claimed_void, "certified b/(1+b) < claimed_void_lb")
    return cert_void


def format_decimal_trunc(r: Fraction, digits: int) -> str:
    neg = r < 0
    ar = -r if neg else r
    scale = 10**digits
    scaled = (ar.numerator * scale) // ar.denominator
    ip, fp = divmod(scaled, scale)
    return f"{'-' if neg else ''}{ip}.{fp:0{digits}d}"


def prevalidate_chain_structure(params) -> None:
    tb = get_req(params, "theorem_b", "parameters")
    c1 = get_req(params, "theorem_c1", "parameters")
    c2 = get_req(params, "theorem_c2_23", "parameters")
    c3 = get_req(params, "theorem_c3_14", "parameters")
    c4 = get_req(params, "theorem_c4_05", "parameters")

    d_inf1_r = parse_rat(get_req(tb, "d_inf1", "theorem_b"), "theorem_b.d_inf1")
    d_inf2_r = parse_rat(get_req(c1, "d_inf2", "theorem_c1"), "theorem_c1.d_inf2")
    r_cut_r = parse_rat(get_req(c1, "r_cut", "theorem_c1"), "theorem_c1.r_cut")
    require(Fraction(0) < d_inf2_r < d_inf1_r, "C1 d_inf2 out of range")
    require(Fraction(0) < r_cut_r <= Fraction(1), "C1 r_cut out of range")
    require((r_cut_r**3) * d_inf1_r >= d_inf2_r, "C1 induction r_cut^3 * d_inf1 < d_inf2")

    d_23_r = parse_rat(get_req(c2, "d_23", "c2_23"), "c2_23.d_23")
    r23 = [parse_rat(x, f"c2_23.r[{i}]") for i, x in enumerate(get_req(c2, "r_vec", "c2_23"))]
    require(len(r23) == 2 and Fraction(0) < r23[1] <= r23[0] <= Fraction(1), "c2_23 r ordering")
    require((r23[0] ** 3) * d_inf2_r >= d_23_r and (r23[1] ** 3) * d_inf1_r >= d_23_r, "c2_23 induction")
    dc2 = parse_rat(get_req(c2, "dc_switch", "c2_23"), "c2_23.dc_switch")
    cur = dc2
    for idx_b, bobj in enumerate(get_req(c2, "dual_bins", "c2_23")):
        lo = parse_rat(get_req(bobj, "dc_lo", "c2_23"), "dc_lo")
        hi = parse_rat(get_req(bobj, "dc_hi", "c2_23"), "dc_hi")
        require(lo == cur and lo < hi <= Fraction(1), f"c2_23.bin[{idx_b}] non-contiguous")
        parse_dual_weights(bobj, 2, f"c2_23.bin[{idx_b}]")
        cur = hi
    require(cur == Fraction(1), "c2_23 dual_bins do not reach 1")

    d_14_r = parse_rat(get_req(c3, "d_14", "c3_14"), "c3_14.d_14")
    r14 = [parse_rat(x, f"c3_14.r[{i}]") for i, x in enumerate(get_req(c3, "r_vec", "c3_14"))]
    require(len(r14) == 3 and Fraction(0) < r14[2] <= r14[1] <= r14[0] <= Fraction(1), "c3_14 r ordering")
    for i, ch in enumerate((d_23_r, d_inf2_r, d_inf1_r)):
        require((r14[i] ** 3) * ch >= d_14_r, f"c3_14 r[{i}]^3 * child < d_14")
    dc3 = parse_rat(get_req(c3, "dc_switch", "c3_14"), "c3_14.dc_switch")
    cur = dc3
    for idx_b, bobj in enumerate(get_req(c3, "dual_bins", "c3_14")):
        lo = parse_rat(get_req(bobj, "dc_lo", "c3_14"), "dc_lo")
        hi = parse_rat(get_req(bobj, "dc_hi", "c3_14"), "dc_hi")
        require(lo == cur and lo < hi <= Fraction(1), f"c3_14.bin[{idx_b}] non-contiguous")
        parse_dual_weights(bobj, 3, f"c3_14.bin[{idx_b}]")
        cur = hi
    require(cur == Fraction(1), "c3_14 dual_bins do not reach 1")

    d_05_r = parse_rat(get_req(c4, "d_05", "c4_05"), "c4_05.d_05")
    r05 = [parse_rat(x, f"c4_05.r[{i}]") for i, x in enumerate(get_req(c4, "r_vec", "c4_05"))]
    require(len(r05) == 4 and Fraction(0) < r05[3] <= r05[2] <= r05[1] <= r05[0] <= Fraction(1), "c4_05 r ordering")
    for i, ch in enumerate((d_14_r, d_23_r, d_inf2_r, d_inf1_r)):
        require((r05[i] ** 3) * ch >= d_05_r, f"c4_05 r[{i}]^3 * child < d_05")
    parse_dual_weights(c4, 4, "c4_05")


def verify_cert_obj(cert, full_stages: bool = True):
    require(isinstance(cert, dict), "root must be JSON object")
    require(get_req(cert, "schema_version", "root") == "c102a_ub_cert_v1", "invalid schema_version")
    require(get_req(cert, "world_record_id", "root") == "WR_86", "invalid world_record_id")
    require(get_req(cert, "constant", "root") == "C_102a", "invalid constant")
    require(get_req(cert, "direction", "root") == "UB", "invalid direction")
    require(get_req(cert, "unconditional", "root") is False, "WR #86 C_102a UB must have unconditional == false")

    sota = get_req(cert, "sota_reference", "root")
    sota_sha = hashlib.sha256(canonical_json_str(sota).encode("utf-8")).hexdigest()
    require(sota_sha == PINNED_SOTA_SHA256, "sota_reference SHA-256 mismatch")

    bridge = get_req(cert, "upstream_bridge", "root")
    bridge_sha = hashlib.sha256(canonical_json_str(bridge).encode("utf-8")).hexdigest()
    require(bridge_sha == PINNED_BRIDGE_SHA256, "upstream_bridge SHA-256 mismatch")
    require(get_req(bridge, "upstream_license", "upstream_bridge") == "MIT", "upstream_bridge must be MIT")

    sota_main = parse_rat(get_req(sota, "live_main_sota_ub", "sota"), "sota.main")
    sota_pr1057 = parse_rat(get_req(sota, "live_pr1057_sota_ub", "sota"), "sota.pr1057")

    params = get_req(cert, "parameters", "root")
    sb = parse_bounded_int(get_req(params, "scale_bits", "parameters"), 54, 54, "parameters.scale_bits")
    require(sb == SCALE_BITS, "scale_bits must equal 54")
    claimed_void = parse_rat(get_req(params, "claimed_void_lb", "parameters"), "parameters.claimed_void_lb")
    claimed_ub = parse_rat(get_req(params, "claimed_ub", "parameters"), "parameters.claimed_ub")
    require(claimed_void > 0 and claimed_ub == Fraction(1) - claimed_void, "claimed_ub != 1 - claimed_void_lb")
    require(claimed_ub < sota_pr1057 < sota_main, "claimed_ub does not strictly beat live main and PR #1057")

    prevalidate_chain_structure(params)
    cg_lo = certify_theorem_A(get_req(params, "theorem_a", "parameters"))
    d_inf1_r, dinf1_lo = certify_theorem_B(get_req(params, "theorem_b", "parameters"))
    if not full_stages:
        return {"sota_sha": sota_sha, "bridge_sha": bridge_sha}

    d_inf2_r, n_c1 = certify_theorem_C1(get_req(params, "theorem_c1", "parameters"), d_inf1_r)
    d_23_r, n_c2 = certify_theorem_C2_23(get_req(params, "theorem_c2_23", "parameters"), d_inf2_r, d_inf1_r)
    d_14_r, n_c3 = certify_theorem_C3_14(get_req(params, "theorem_c3_14", "parameters"), d_23_r, d_inf2_r, d_inf1_r)
    d_05_r, d05_lo, n_c4 = certify_theorem_C4_05(get_req(params, "theorem_c4_05", "parameters"), d_14_r, d_23_r, d_inf2_r, d_inf1_r)

    check_corollary_void(cg_lo, d_05_r, claimed_void)

    return {
        "sota_sha": sota_sha,
        "bridge_sha": bridge_sha,
        "cg_lo": cg_lo,
        "d_inf1_lo": dinf1_lo,
        "d_inf1": d_inf1_r,
        "d_inf2": d_inf2_r,
        "d_23": d_23_r,
        "d_14": d_14_r,
        "d_05": d_05_r,
        "d05_lo": d05_lo,
        "n_c1": n_c1,
        "n_c2": n_c2,
        "n_c3": n_c3,
        "n_c4": n_c4,
        "claimed_void": claimed_void,
        "claimed_ub": claimed_ub,
        "sota_main": sota_main,
        "sota_pr1057": sota_pr1057,
        "gain_main": sota_main - claimed_ub,
        "gain_pr1057": sota_pr1057 - claimed_ub,
    }


def expect_reject(name: str, fn) -> None:
    rejected = False
    try:
        fn()
    except VerificationError:
        rejected = True
    if not rejected:
        fail(f"Negative control {name} FAILED TO REJECT")


def run_negative_controls(base_cert, res) -> int:
    expect_reject("NC-01_float_literal", lambda: strict_json_loads('{"x": 0.999999998}'))
    expect_reject("NC-02_sci_notation", lambda: strict_json_loads('{"x": 1.59e-9}'))
    expect_reject("NC-03_nan_token", lambda: strict_json_loads('{"x": NaN}'))
    expect_reject("NC-04_nested_dup_key", lambda: strict_json_loads('{"a": {"k": 1, "k": 2}}'))
    expect_reject("NC-05_invalid_unicode", lambda: strict_json_loads('{"s": "\\uZZZZ"}'))
    expect_reject("NC-06_lone_surrogate", lambda: strict_json_loads('{"s": "\\uD800"}'))
    expect_reject("NC-07_non_ascii_digit", lambda: parse_rat("\u0661/2", "nc07"))
    expect_reject("NC-08_superscript_digit", lambda: parse_rat("\u00b2/3", "nc08"))

    c = copy.deepcopy(base_cert); c["unconditional"] = True
    expect_reject("NC-09_forged_unconditional_true", lambda: verify_cert_obj(c, full_stages=False))

    c = copy.deepcopy(base_cert); c["sota_reference"]["live_pr1057_sota_ub"] = "1/1"
    expect_reject("NC-10_forged_sota_pin", lambda: verify_cert_obj(c, full_stages=False))

    c = copy.deepcopy(base_cert); c["upstream_bridge"]["upstream_license"] = "Apache-2.0"
    expect_reject("NC-11_forged_upstream_bridge", lambda: verify_cert_obj(c, full_stages=False))

    c = copy.deepcopy(base_cert); c["parameters"]["claimed_ub"] = "999999999/1000000000"
    expect_reject("NC-12_ub_void_mismatch", lambda: verify_cert_obj(c, full_stages=False))

    c = copy.deepcopy(base_cert); c["parameters"]["theorem_a"]["g5"] = "1/2"
    expect_reject("NC-13_theorem_a_g5_violation", lambda: verify_cert_obj(c, full_stages=False))

    c = copy.deepcopy(base_cert); c["parameters"]["theorem_b"]["d_inf1"] = "1/5"
    expect_reject("NC-14_theorem_b_inflated_dinf1", lambda: verify_cert_obj(c, full_stages=False))

    c = copy.deepcopy(base_cert); c["parameters"]["theorem_c1"]["r_cut"] = "1/10"
    expect_reject("NC-15_c1_induction_radius_violation", lambda: verify_cert_obj(c, full_stages=False))

    c = copy.deepcopy(base_cert); c["parameters"]["theorem_c2_23"]["dual_bins"][0]["dc_lo"] = "42/100"
    expect_reject("NC-16_c2_23_bin_gap", lambda: verify_cert_obj(c, full_stages=False))

    c = copy.deepcopy(base_cert); c["parameters"]["theorem_c3_14"]["dual_bins"][0]["lams"][0] = "-1/1000"
    expect_reject("NC-17_negative_dual_multiplier", lambda: verify_cert_obj(c, full_stages=False))

    c = copy.deepcopy(base_cert); c["parameters"]["theorem_c4_05"]["r_vec"][0] = "1/10"
    expect_reject("NC-18_c4_05_induction_violation", lambda: verify_cert_obj(c, full_stages=False))

    c = copy.deepcopy(base_cert); c["parameters"]["theorem_c4_05"]["mw_targets"][0] = "0/1"
    p_nc = c["parameters"]
    expect_reject(
        "NC-19_c4_05_forged_mw_target",
        lambda: certify_theorem_C4_05(
            p_nc["theorem_c4_05"],
            parse_rat(p_nc["theorem_c3_14"]["d_14"], "d14"),
            parse_rat(p_nc["theorem_c2_23"]["d_23"], "d23"),
            parse_rat(p_nc["theorem_c1"]["d_inf2"], "dinf2"),
            parse_rat(p_nc["theorem_b"]["d_inf1"], "dinf1"),
        ),
    )

    c = copy.deepcopy(base_cert); c["parameters"]["theorem_a"]["chord_n_bins"] = 10**40
    expect_reject("NC-20_huge_int_bounds", lambda: verify_cert_obj(c, full_stages=False))

    b_rat = Fraction(res["cg_lo"], ONE) * res["d_05"]
    cert_void = b_rat / (Fraction(1, 1) + b_rat)
    poc1_void = Fraction(159793703057, 10**20)
    if not (cert_void < poc1_void < b_rat):
        poc1_void = (b_rat + cert_void) / 2
    expect_reject("NC-21_poc1_corollary_b_over_1_plus_b", lambda: check_corollary_void(res["cg_lo"], res["d_05"], poc1_void))

    c = copy.deepcopy(base_cert)
    c["parameters"]["claimed_void_lb"] = "8/100000000"
    c["parameters"]["claimed_ub"] = "99999992/100000000"
    c["parameters"]["theorem_c4_05"]["d_05"] = "1/500"
    c["parameters"]["theorem_c4_05"]["r_vec"] = ["1/1", "1/1", "1/1", "1/1"]
    c["parameters"]["theorem_c4_05"]["mw_targets"] = ["250/1", "250/1", "250/1", "250/1"]
    expect_reject("NC-22_poc2_mw_targets_wraparound", lambda: verify_cert_obj(c, full_stages=False))

    c = copy.deepcopy(base_cert)
    c["parameters"]["theorem_c4_05"]["rhos"] = ["1/2"] * 65
    c["parameters"]["theorem_c4_05"]["lams"] = ["1/100"] * 65
    expect_reject("NC-23_excess_dual_radii_M", lambda: verify_cert_obj(c, full_stages=False))

    c = copy.deepcopy(base_cert)
    c["parameters"]["claimed_void_lb"] = "7/10000000"
    c["parameters"]["claimed_ub"] = "9999993/10000000"
    c["parameters"]["theorem_a"]["d"] = "3/10"
    c["parameters"]["theorem_a"]["rv"] = "152409397/1250000000"
    c["parameters"]["theorem_a"]["chord_n_bins"] = 64
    expect_reject("NC-24_poc3_theorem_a_shift_wrap", lambda: verify_cert_obj(c, full_stages=False))

    return 24


def main() -> int:
    cert_path = Path(sys.argv[1]) if len(sys.argv) >= 2 else Path(__file__).resolve().parent / "c102a_ub_cert.json"
    try:
        sha256_self_test()
        raw_bytes = cert_path.read_bytes()
        cert_sha = hashlib.sha256(raw_bytes).hexdigest()
        text = raw_bytes.decode("utf-8")
        cert = strict_json_loads(text)
        res = verify_cert_obj(cert)
        nc_passed = run_negative_controls(cert, res)

        print("C_102a UB INDEPENDENT VERIFICATION")
        print(f"CERT_SHA256: {cert_sha}")
        print(f"SOTA_PIN_SHA256: {res['sota_sha']}")
        print(f"BRIDGE_PIN_SHA256: {res['bridge_sha']}")
        print("UNCONDITIONAL: false")
        print(f"THEOREM_A_C_GLOBAL_LB: {format_decimal_trunc(Fraction(res['cg_lo'], ONE), 10)}")
        print(f"CHAIN_BOUNDS: inf1={res['d_inf1']} inf2={res['d_inf2']} c23={res['d_23']} c14={res['d_14']} c05={res['d_05']}")
        print(f"CERTIFIED_2D_NODES: c1={res['n_c1']} c2={res['n_c2']} c3={res['n_c3']} c4={res['n_c4']} (4D_BNB=0)")
        print(f"CLAIMED_VOID_LB: {res['claimed_void'].numerator}/{res['claimed_void'].denominator}")
        print(f"CLAIMED_UB: {res['claimed_ub'].numerator}/{res['claimed_ub'].denominator}")
        print(f"CLAIMED_UB_DEC15: {format_decimal_trunc(res['claimed_ub'], 15)}")
        print(f"SOTA_MAIN_UB: {res['sota_main'].numerator}/{res['sota_main'].denominator}")
        print(f"SOTA_PR1057_UB: {res['sota_pr1057'].numerator}/{res['sota_pr1057'].denominator}")
        print(f"GAIN_VS_MAIN: {res['gain_main'].numerator}/{res['gain_main'].denominator}")
        print(f"GAIN_VS_PR1057: {res['gain_pr1057'].numerator}/{res['gain_pr1057'].denominator}")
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
