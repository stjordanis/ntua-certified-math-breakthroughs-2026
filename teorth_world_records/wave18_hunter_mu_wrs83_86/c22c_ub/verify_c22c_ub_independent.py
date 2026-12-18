#!/usr/bin/env python3
"""Independent zero-float verifier (Engine 1: pure Python 3 stdlib) for WR #84 (C_22c UB).

Certifies C_22c <= Rop(3_1) <= 32742935101/1000000000 = 32.742935101
  < 163714675593/5000000000 = 32.7429351186 (PR #1107)
  < 163714675631/5000000000 = 32.7429351262 (PR #1087)
  < 327429351547/10000000000 = 32.7429351547 ([V2026e], live main).

100% UNCONDITIONAL self-contained geometric & topological certification from first principles:
  0. Certifies pi enclosure via Machin's exact rational arctangent identity, and certifies
     exact D_3 subset SO(3) orthogonality (Q_g^T Q_g = I, det Q_g = +1) & closure,
  1. Certifies exact arclength L(gamma) via dyadic midpoint rule + certified f'' remainder
     and confirms global C^{1,1} knot continuity (positive cubic handles c0, c1 > 0, unit
     tangents aligned across every knot and across D_3 reflection axes),
  2. Certifies pointwise curvature kappa(t) <= 1 / r_cert everywhere via centered Taylor
     and mean-value interval enclosure on all K = 232 cubic segments,
  3. Certifies NO doubly-critical self-distance <= 2 * r_cert anywhere on the full 6-fold
     D_3 curve using exact D_3 symmetry reduction (g in {0,1,2,3,5}, upper-triangular on
     involutions), 3D AABB pre-filtering, short-arc pruning, centered MVF, and the exact
     2nd-order backward-Taylor doubly-critical lower bound,
  4. Certifies trefoil knot type 3_1 via planar immersion (||v_2d||^2 > 0), planar curvature
     bound kappa_2d, Poincare-Miranda existence + Banach contraction uniqueness
     (||I - M * J(B*)||_inf < 1) + strict over-crossing (dz > 0) inside B*, and global
     xy-crossing exclusion outside B* (giving an alternating 3-crossing D_3 diagram).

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

PINNED_SOTA_SHA256 = "4f88b34eebce7a8a2515fdf0e3430431a50b24638f41680daf8c440ac9cdb862"

SCALE_BITS = 52
ONE = 1 << SCALE_BITS
MASK52 = ONE - 1
LIM = 1 << 62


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
# Pure-Integer Fixed-Point Interval Arithmetic (SCALE_BITS = 52, |x| <= 2^62)
# ---------------------------------------------------------------------------
def check_i64(x: int) -> int:
    if x < -LIM or x > LIM:
        fail("fixed-point overflow")
    return x


def fl52(x: int) -> int:
    return check_i64(x >> 52)


def ce52(x: int) -> int:
    return check_i64(-((-x) >> 52))


def div_fl(a: int, b: int) -> int:
    require(b != 0, "division by zero")
    num = a << 52
    if b < 0:
        num = -num
        b = -b
    return check_i64(num // b)


def div_ce(a: int, b: int) -> int:
    require(b != 0, "division by zero")
    num = a << 52
    if b < 0:
        num = -num
        b = -b
    return check_i64(-((-num) // b))


def sqrt_fl(a: int) -> int:
    require(a >= 0, "sqrt of negative")
    x = a << 52
    r = isqrt(x)
    require(r * r <= x < (r + 1) * (r + 1), "isqrt postcondition failed")
    return check_i64(r)


def sqrt_ce(a: int) -> int:
    require(a >= 0, "sqrt of negative")
    x = a << 52
    r = isqrt(x)
    if r * r < x:
        r += 1
    require(r * r >= x, "isqrt ceil postcondition failed")
    return check_i64(r)


def iv_from_rat(r: Fraction):
    num = r.numerator << 52
    den = r.denominator
    return (check_i64(num // den), check_i64(-((-num) // den)))


def iv_add(a, b):
    return (check_i64(a[0] + b[0]), check_i64(a[1] + b[1]))


def iv_sub(a, b):
    return (check_i64(a[0] - b[1]), check_i64(a[1] - b[0]))


def iv_neg(a):
    return (check_i64(-a[1]), check_i64(-a[0]))


def iv_sc(a, k: int):
    if k >= 0:
        return (check_i64(a[0] * k), check_i64(a[1] * k))
    return (check_i64(a[1] * k), check_i64(a[0] * k))


def iv_shl(a, sh: int):
    require(0 <= sh <= 30, "invalid shift")
    return (check_i64(a[0] << sh), check_i64(a[1] << sh))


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
    return (fl52(mn), ce52(mx))


def iv_sqr(a):
    al, ah = a
    if al <= 0 <= ah:
        p1 = al * al
        p2 = ah * ah
        return (0, ce52(p1 if p1 >= p2 else p2))
    p1 = al * al
    p2 = ah * ah
    if p1 <= p2:
        l = fl52(p1)
        return (0 if l < 0 else l, ce52(p2))
    l = fl52(p2)
    return (0 if l < 0 else l, ce52(p1))


def iv_div(a, b):
    al, ah = a
    bl, bh = b
    require(bl > 0 or bh < 0, "interval division by zero")
    l1 = div_fl(al, bl)
    l2 = div_fl(al, bh)
    l3 = div_fl(ah, bl)
    l4 = div_fl(ah, bh)
    h1 = div_ce(al, bl)
    h2 = div_ce(al, bh)
    h3 = div_ce(ah, bl)
    h4 = div_ce(ah, bh)
    return (min(l1, l2, l3, l4), max(h1, h2, h3, h4))


def iv_sqrt(a):
    require(a[0] >= 0, "iv_sqrt of negative")
    return (sqrt_fl(a[0]), sqrt_ce(a[1]))


def v_add(a, b):
    return (iv_add(a[0], b[0]), iv_add(a[1], b[1]), iv_add(a[2], b[2]))


def v_sub(a, b):
    return (iv_sub(a[0], b[0]), iv_sub(a[1], b[1]), iv_sub(a[2], b[2]))


def v_sc(a, k: int):
    return (iv_sc(a[0], k), iv_sc(a[1], k), iv_sc(a[2], k))


def v_smul(s, a):
    return (iv_mul(s, a[0]), iv_mul(s, a[1]), iv_mul(s, a[2]))


def v_dot(a, b):
    return iv_add(iv_add(iv_mul(a[0], b[0]), iv_mul(a[1], b[1])), iv_mul(a[2], b[2]))


def v_n2(a):
    return iv_add(iv_add(iv_sqr(a[0]), iv_sqr(a[1])), iv_sqr(a[2]))


def v_cross(a, b):
    return (
        iv_sub(iv_mul(a[1], b[2]), iv_mul(a[2], b[1])),
        iv_sub(iv_mul(a[2], b[0]), iv_mul(a[0], b[2])),
        iv_sub(iv_mul(a[0], b[1]), iv_mul(a[1], b[0])),
    )


def mat_apply(M, v):
    return (
        iv_add(iv_add(iv_mul(M[0][0], v[0]), iv_mul(M[0][1], v[1])), iv_mul(M[0][2], v[2])),
        iv_add(iv_add(iv_mul(M[1][0], v[0]), iv_mul(M[1][1], v[1])), iv_mul(M[1][2], v[2])),
        iv_add(iv_add(iv_mul(M[2][0], v[0]), iv_mul(M[2][1], v[1])), iv_mul(M[2][2], v[2])),
    )


def mat_mul(A, B):
    C = []
    for i in range(3):
        row = []
        for j in range(3):
            s = (0, 0)
            for k in range(3):
                s = iv_add(s, iv_mul(A[i][k], B[k][j]))
            row.append(s)
        C.append(tuple(row))
    return tuple(C)


def fmt_fixed(raw: int, dec: int, round_up: bool) -> str:
    neg = raw < 0
    ax = -raw if neg else raw
    p10 = 10**dec
    sc = ax * p10
    up_mag = (not round_up) if neg else round_up
    q = ((sc + MASK52) >> 52) if up_mag else (sc >> 52)
    ip, fp = divmod(q, p10)
    return f"{'-' if (neg and q > 0) else ''}{ip}.{fp:0{dec}d}"


def format_decimal_trunc(r: Fraction, digits: int) -> str:
    neg = r < 0
    ar = -r if neg else r
    scale = 10**digits
    scaled = (ar.numerator * scale) // ar.denominator
    ip, fp = divmod(scaled, scale)
    return f"{'-' if neg else ''}{ip}.{fp:0{digits}d}"


# ---------------------------------------------------------------------------
# First-Principles Machin Exact Certification of Pi Enclosure
# ---------------------------------------------------------------------------
def atan_recip_bounds(m: int, terms: int):
    # Alternating series: atan(1/m) = sum_{k=0}^{n-1} (-1)^k / ((2k+1) * m^(2k+1))
    # Even partial sum is strict UB, odd partial sum is strict LB!
    s = Fraction(0)
    p = m
    m2 = m * m
    for k in range(terms):
        term = Fraction(1, (2 * k + 1) * p)
        if k & 1 == 0:
            s += term
        else:
            s -= term
        p *= m2
    # terms is even -> last added was negative (k = terms-1 odd) -> s is LB; next term gives UB
    ub = s + Fraction(1, (2 * terms + 1) * p)
    return s, ub


def certify_pi_enclosure(pi_lo_raw: int, pi_hi_raw: int):
    a5_lo, a5_hi = atan_recip_bounds(5, 24)
    a239_lo, a239_hi = atan_recip_bounds(239, 10)
    pi_lo_rat = 16 * a5_lo - 4 * a239_hi
    pi_hi_rat = 16 * a5_hi - 4 * a239_lo
    require(Fraction(pi_lo_raw, ONE) <= pi_lo_rat, "pi_enclosure lower bound exceeds true pi")
    require(Fraction(pi_hi_raw, ONE) >= pi_hi_rat, "pi_enclosure upper bound below true pi")
    require(pi_lo_raw < pi_hi_raw and pi_hi_raw - pi_lo_raw <= 2, "pi_enclosure too wide")
    return (pi_lo_raw, pi_hi_raw)


# ---------------------------------------------------------------------------
# Fast Cubic Evaluation (Exact SCALE_BITS = 52 Interval Arithmetic)
# ---------------------------------------------------------------------------
def flatten_cs(cs):
    out = []
    for d in range(3):
        for k in range(4):
            out.append(cs[k][d][0])
            out.append(cs[k][d][1])
    return tuple(out)


def eval_p_fast(c_flat, t0: int, t1: int):
    tc = (t0 + t1) >> 1
    r = t1 - tc
    if tc - t0 > r:
        r = tc - t0
    r2 = -((-(r * r)) >> 52)
    r3 = -((-(r * r2)) >> 52)
    out = []
    for off in (0, 8, 16):
        c0l, c0h, c1l, c1h, c2l, c2h, c3l, c3h = c_flat[off : off + 8]
        t3l = (tc * c3l) >> 52
        t3h = -((-(tc * c3h)) >> 52)
        b2l = c2l + 3 * t3l
        b2h = c2h + 3 * t3h
        u1l = 2 * c2l + 3 * t3l
        u1h = 2 * c2h + 3 * t3h
        b1l = c1l + ((tc * u1l) >> 52)
        b1h = c1h + (-((-(tc * u1h)) >> 52))
        w2l = c2l + t3l
        w2h = c2h + t3h
        w1l = c1l + ((tc * w2l) >> 52)
        w1h = c1h + (-((-(tc * w2h)) >> 52))
        b0l = c0l + ((tc * w1l) >> 52)
        b0h = c0h + (-((-(tc * w1h)) >> 52))
        m1 = -b1l if -b1l > b1h else b1h
        if m1 < 0:
            m1 = 0
        hb1 = -((-(r * m1)) >> 52)
        m3 = -c3l if -c3l > c3h else c3h
        if m3 < 0:
            m3 = 0
        hb3 = -((-(r3 * m3)) >> 52)
        h2l = ((r2 * b2l) >> 52) if b2l < 0 else 0
        h2h = (-((-(r2 * b2h)) >> 52)) if b2h > 0 else 0
        pl = b0l - hb1 + h2l - hb3
        ph = b0h + hb1 + h2h + hb3
        if pl < -LIM or ph > LIM:
            fail("eval_p_fast overflow")
        out.append((pl, ph, b0l, b0h, b1l, b1h, b2l, b2h, c3l, c3h))
    return out, r, r2


def eval_va_from_b(b_out, r: int, r2: int):
    v = []
    a = []
    for _, _, _, _, b1l, b1h, b2l, b2h, b3l, b3h in b_out:
        m2 = -b2l if -b2l > b2h else b2h
        if m2 < 0:
            m2 = 0
        hb2 = -((-(r * m2)) >> 52)
        h2l = ((r2 * b3l) >> 52) if b3l < 0 else 0
        h2h = (-((-(r2 * b3h)) >> 52)) if b3h > 0 else 0
        vl = b1l - 2 * hb2 + 3 * h2l
        vh = b1h + 2 * hb2 + 3 * h2h
        m3 = -b3l if -b3l > b3h else b3h
        if m3 < 0:
            m3 = 0
        hb3 = -((-(r * m3)) >> 52)
        al = 2 * b2l - 6 * hb3
        ah = 2 * b2h + 6 * hb3
        if vl < -LIM or vh > LIM or al < -LIM or ah > LIM:
            fail("eval_va overflow")
        v.append((vl, vh))
        a.append((al, ah))
    return (v[0], v[1], v[2]), (a[0], a[1], a[2])


# ---------------------------------------------------------------------------
# Curve Loader + Stages 1..4 Certification
# ---------------------------------------------------------------------------
def build_curve(params, curve_rats):
    deg = parse_bounded_int(get_req(params, "degree", "parameters"), 3, 3, "parameters.degree")
    K = parse_bounded_int(get_req(params, "segments_per_sixth", "parameters"), 1, 2000, "parameters.segments_per_sixth")
    tot_segs = parse_bounded_int(get_req(params, "total_segments", "parameters"), 6, 12000, "parameters.total_segments")
    require(tot_segs == 6 * K, "total_segments != 6 * K")
    require(get_req(params, "symmetry_group", "parameters") == "D3_SO3_6fold", "invalid symmetry_group")
    sb = parse_bounded_int(get_req(params, "scale_bits", "parameters"), 52, 52, "parameters.scale_bits")
    require(sb == SCALE_BITS, "scale_bits must be 52")

    raw_pi = get_req(params, "pi_enclosure_raw", "parameters")
    require(isinstance(raw_pi, list) and len(raw_pi) == 2, "pi_enclosure_raw must be 2-list")
    pi_lo = parse_strict_uint_str(raw_pi[0], "pi_enclosure_raw[0]", allow_zero=False)
    pi_hi = parse_strict_uint_str(raw_pi[1], "pi_enclosure_raw[1]", allow_zero=False)
    pi_iv = certify_pi_enclosure(pi_lo, pi_hi)

    require(isinstance(curve_rats, list) and len(curve_rats) == 8 * K, "curve_params_rat length mismatch")
    x_iv = [iv_from_rat(parse_rat(s, f"curve[{i}]")) for i, s in enumerate(curve_rats)]

    Z0 = (0, 0)
    P1 = (ONE, ONE)
    M1 = (-ONE, -ONE)
    MH = (-(ONE >> 1), -(ONE >> 1))
    S3 = iv_div(iv_sqrt((3 * ONE, 3 * ONE)), (2 * ONE, 2 * ONE))
    chk3 = iv_sc(iv_sqr(S3), 4)
    require(chk3[0] <= 3 * ONE <= chk3[1], "sqrt(3)/2 enclosure failed")

    I_m = ((P1, Z0, Z0), (Z0, P1, Z0), (Z0, Z0, P1))
    R_m = ((MH, S3, Z0), (iv_neg(S3), MH, Z0), (Z0, Z0, P1))
    F_m = ((P1, Z0, Z0), (Z0, M1, Z0), (Z0, Z0, M1))
    R2_m = mat_mul(R_m, R_m)
    Q = (I_m, mat_mul(R_m, F_m), R_m, mat_mul(R2_m, F_m), R2_m, F_m)

    # Explicitly certify SO(3) orthogonality (Q_g^T Q_g contains I) and det(Q_g) contains +1
    for g in range(6):
        M = Q[g]
        Mt = ((M[0][0], M[1][0], M[2][0]), (M[0][1], M[1][1], M[2][1]), (M[0][2], M[1][2], M[2][2]))
        P = mat_mul(Mt, M)
        for i in range(3):
            for j in range(3):
                tgt = ONE if i == j else 0
                require(P[i][j][0] <= tgt <= P[i][j][1], f"Q[{g}] not orthogonal")
        det_g = iv_sub(
            iv_add(
                iv_mul(M[0][0], iv_sub(iv_mul(M[1][1], M[2][2]), iv_mul(M[1][2], M[2][1]))),
                iv_mul(M[0][2], iv_sub(iv_mul(M[1][0], M[2][1]), iv_mul(M[1][1], M[2][0]))),
            ),
            iv_mul(M[0][1], iv_sub(iv_mul(M[1][0], M[2][2]), iv_mul(M[1][2], M[2][0]))),
        )
        require(det_g[0] <= ONE <= det_g[1], f"Q[{g}] det != +1")

    e_r = (MH, S3, Z0)
    e_phi = (iv_neg(S3), MH, Z0)
    e_z = (Z0, Z0, P1)

    Pk = [None] * (K + 1)
    Tk = [None] * (K + 1)
    Pk[0] = (x_iv[0], Z0, Z0)
    Tk[0] = (Z0, x_iv[1], x_iv[2])
    for m in range(1, K):
        off = 3 + 6 * (m - 1)
        Pk[m] = (x_iv[off], x_iv[off + 1], x_iv[off + 2])
        Tk[m] = (x_iv[off + 3], x_iv[off + 4], x_iv[off + 5])
    offK = 6 * K - 3
    Pk[K] = v_smul(x_iv[offK], e_r)
    Tk[K] = v_add(v_smul(x_iv[offK + 1], e_phi), v_smul(x_iv[offK + 2], e_z))

    Tu = []
    for m in range(K + 1):
        n2 = v_n2(Tk[m])
        require(n2[0] > 0, f"zero tangent norm at knot {m}")
        Tu.append(v_smul(iv_div(P1, iv_sqrt(n2)), Tk[m]))

    # Certify D_3 reflection boundary conditions (C^1 closure at m=0 under Q[5]=F and m=K under Q[1]=RF):
    # Q[5](Pk[0]) = Pk[0], Q[5](Tu[0]) = -Tu[0]; Q[1](Pk[K]) = Pk[K], Q[1](Tu[K]) = -Tu[K]
    q5_p0 = mat_apply(Q[5], Pk[0])
    q5_t0 = mat_apply(Q[5], Tu[0])
    q1_pk = mat_apply(Q[1], Pk[K])
    q1_tk = mat_apply(Q[1], Tu[K])
    for d in range(3):
        require(iv_sub(q5_p0[d], Pk[0][d])[0] <= 0 <= iv_sub(q5_p0[d], Pk[0][d])[1], "Q[5] boundary pos mismatch")
        require(iv_add(q5_t0[d], Tu[0][d])[0] <= 0 <= iv_add(q5_t0[d], Tu[0][d])[1], "Q[5] boundary tan mismatch")
        require(iv_sub(q1_pk[d], Pk[K][d])[0] <= 0 <= iv_sub(q1_pk[d], Pk[K][d])[1], "Q[1] boundary pos mismatch")
        require(iv_add(q1_tk[d], Tu[K][d])[0] <= 0 <= iv_add(q1_tk[d], Tu[K][d])[1], "Q[1] boundary tan mismatch")

    offS = 6 * K
    segs = []
    for m in range(K):
        c0i = x_iv[offS + 2 * m]
        c1i = x_iv[offS + 2 * m + 1]
        require(c0i[0] > 0 and c1i[0] > 0, f"non-positive Bezier handle at seg {m}")
        P0 = Pk[m]
        P1b = v_add(Pk[m], v_smul(c0i, Tu[m]))
        P2b = v_sub(Pk[m + 1], v_smul(c1i, Tu[m + 1]))
        P3 = Pk[m + 1]
        m0 = P0
        m1 = v_sc(v_sub(P1b, P0), 3)
        m2 = v_sc(v_add(v_sub(P0, v_sc(P1b, 2)), P2b), 3)
        m3 = v_add(v_sub(P3, P0), v_sc(v_sub(P1b, P2b), 3))
        mono = (m0, m1, m2, m3)
        v_est = iv_sqrt(v_n2(m1))[1]
        ep = 0
        while ep < 6 and (v_est << ep) < (ONE >> 1):
            ep += 1
        while ep > 0:
            ok_e = True
            for k in range(1, 4):
                for d in range(3):
                    a_m = -mono[k][d][0] if mono[k][d][0] < 0 else mono[k][d][0]
                    b_m = -mono[k][d][1] if mono[k][d][1] < 0 else mono[k][d][1]
                    if ((a_m if a_m > b_m else b_m) << (k * ep)) > 64 * ONE:
                        ok_e = False
                        break
                if not ok_e:
                    break
            if ok_e:
                break
            ep -= 1
        cs = tuple(tuple(iv_shl(mono[k][d], k * ep) for d in range(3)) for k in range(4))
        segs.append((ep, ONE >> ep, cs))

    all_segs = [[(e, tmax, tuple(mat_apply(Q[g], c) for c in cs)) for (e, tmax, cs) in segs] for g in range(6)]
    all_flat = [[(e, tmax, flatten_cs(cs)) for (e, tmax, cs) in all_segs[g]] for g in range(6)]
    return K, pi_iv, segs, all_segs, all_flat


def certify_arclength(K: int, segs, all_flat, n_tab: int, sub_per_tab: int):
    total_sub = n_tab * sub_per_tab
    require(n_tab > 0 and (n_tab & (n_tab - 1)) == 0, "n_tab must be power of 2")
    require(sub_per_tab > 0 and (sub_per_tab & (sub_per_tab - 1)) == 0, "sub_per_tab must be power of 2")
    ntab_bits = n_tab.bit_length() - 1
    sub_bits = total_sub.bit_length() - 1
    inv3 = iv_div((ONE, ONE), (3 * ONE, 3 * ONE))
    s_tab = [(0, 0)]
    acc = (0, 0)
    for m in range(K):
        e, tmax, cf = all_flat[0][m]
        step_shift = e + sub_bits
        require(step_shift + 1 <= SCALE_BITS, "arclength step underflow")
        step_raw = ONE >> step_shift
        half_raw = ONE >> (step_shift + 1)
        d3_div3 = iv_mul(inv3, iv_mul((half_raw, half_raw), iv_sqr((half_raw, half_raw))))
        jc = v_sc(segs[m][2][3], 6)
        for r_i in range(n_tab):
            for s_i in range(sub_per_tab):
                ta = (r_i * sub_per_tab + s_i) * step_raw
                tb = ta + step_raw
                bo, rr, rr2 = eval_p_fast(cf, ta, tb)
                ve, ae = eval_va_from_b(bo, rr, rr2)
                vc = ((bo[0][4], bo[0][5]), (bo[1][4], bo[1][5]), (bo[2][4], bo[2][5]))
                v2c = v_n2(vc)
                v2e = v_n2(ve)
                require(v2c[0] > 0 and v2e[0] > 0, "zero speed during arclength")
                fc = iv_sqrt(v2c)
                fe = iv_sqrt(v2e)
                fpe = iv_div(v_dot(ve, ae), fe)
                fppe = iv_div(iv_sub(iv_add(v_dot(ve, jc), v_n2(ae)), iv_sqr(fpe)), fe)
                ds = iv_add(iv_mul((step_raw, step_raw), fc), iv_mul(d3_div3, fppe))
                require(ds[0] > 0, "non-positive arclength element")
                acc = iv_add(acc, ds)
            s_tab.append(acc)
    L_fund = acc
    L_tot = iv_sc(L_fund, 6)
    return L_fund, L_tot, s_tab, ntab_bits


def arclen_pos(g: int, m: int, t0: int, t1: int, segs, s_tab, L_fund, n_tab: int, ntab_bits: int):
    sh = SCALE_BITS - segs[m][0] - ntab_bits
    i0 = t0 >> sh
    i1 = (t1 + ((1 << sh) - 1)) >> sh
    if i0 < 0:
        i0 = 0
    if i0 >= n_tab:
        i0 = n_tab - 1
    if i1 < 0:
        i1 = 0
    if i1 > n_tab:
        i1 = n_tab
    sf = (s_tab[m * n_tab + i0][0], s_tab[m * n_tab + i1][1])
    if (g & 1) == 0:
        return (L_fund[0] * g + sf[0], L_fund[1] * g + sf[1])
    return (L_fund[0] * (g + 1) - sf[1], L_fund[1] * (g + 1) - sf[0])


def certify_curvature(K: int, segs, all_flat, r_cert):
    inv_r2_lo = iv_div((ONE, ONE), iv_sqr(r_cert))[0]
    k_boxes = 0
    max_k2_hi = 0
    for m in range(K):
        e, tmax, cf = all_flat[0][m]
        jc = v_sc(segs[m][2][3], 6)
        stk = [(0, tmax, 0)]
        while stk:
            a, b, dep = stk.pop()
            k_boxes += 1
            bo, rad, rad2 = eval_p_fast(cf, a, b)
            ve, ae = eval_va_from_b(bo, rad, rad2)
            v2e = v_n2(ve)
            require(v2e[0] > 0, f"curvature: zero speed on seg {m}")
            we = v_cross(ve, ae)
            v6e = iv_mul(v2e, iv_sqr(v2e))
            k_dir = iv_div(v_n2(we), v6e)
            vc = ((bo[0][4], bo[0][5]), (bo[1][4], bo[1][5]), (bo[2][4], bo[2][5]))
            ac = (
                (2 * bo[0][6], 2 * bo[0][7]),
                (2 * bo[1][6], 2 * bo[1][7]),
                (2 * bo[2][6], 2 * bo[2][7]),
            )
            v2c = v_n2(vc)
            wc = v_cross(vc, ac)
            kc = iv_div(v_n2(wc), iv_mul(v2c, iv_sqr(v2c)))
            vxj = v_cross(ve, jc)
            kpe = iv_sub(
                iv_div(iv_sc(v_dot(we, vxj), 2), v6e),
                iv_div(iv_sc(iv_mul(k_dir, v_dot(ve, ae)), 6), v2e),
            )
            kmv = iv_add(kc, iv_mul(kpe, (-rad, rad)))
            khi = k_dir[1] if k_dir[1] < kmv[1] else kmv[1]
            if khi <= inv_r2_lo:
                if khi > max_k2_hi:
                    max_k2_hi = khi
                continue
            require(dep < 24, f"curvature certification failed on seg {m}")
            mid = (a + b) >> 1
            stk.append((a, mid, dep + 1))
            stk.append((mid, b, dep + 1))
    return k_boxes, max_k2_hi


def certify_doubly_critical(K: int, segs, all_flat, aabb, pi_iv, r_cert, L_fund, L_tot, s_tab, n_tab: int, ntab_bits: int):
    pi_r_lo = iv_mul(pi_iv, r_cert)[0]
    four_r2_hi = iv_sc(iv_sqr(r_cert), 4)[1]
    dc_boxes = 0
    for g in (0, 1, 2, 3, 5):
        sym_tri = g != 2
        for mi in range(K):
            bi = aabb[0][mi]
            ei, tmaxi, cfi = all_flat[0][mi]
            for mj in range(mi if sym_tri else 0, K):
                bj = aabb[g][mj]
                dx = bj[0][0] - bi[0][1] if bj[0][0] > bi[0][1] else (bi[0][0] - bj[0][1] if bi[0][0] > bj[0][1] else 0)
                dy = bj[1][0] - bi[1][1] if bj[1][0] > bi[1][1] else (bi[1][0] - bj[1][1] if bi[1][0] > bj[1][1] else 0)
                dz = bj[2][0] - bi[2][1] if bj[2][0] > bi[2][1] else (bi[2][0] - bj[2][1] if bi[2][0] > bj[2][1] else 0)
                if ((dx * dx + dy * dy + dz * dz) >> 52) > four_r2_hi:
                    continue
                ej, tmaxj, cfj = all_flat[g][mj]
                pi_s = arclen_pos(0, mi, 0, tmaxi, segs, s_tab, L_fund, n_tab, ntab_bits)
                pj_s = arclen_pos(g, mj, 0, tmaxj, segs, s_tab, L_fund, n_tab, ntab_bits)
                dsl = pj_s[0] - pi_s[1]
                dsh = pj_s[1] - pi_s[0]
                alo = -dsl if dsl < 0 else dsl
                ahi = -dsh if dsh < 0 else dsh
                max_a = alo if alo > ahi else ahi
                min_a = 0 if (dsl <= 0 <= dsh) else (alo if alo < ahi else ahi)
                if max_a < pi_r_lo or (L_tot[1] - min_a) < pi_r_lo:
                    continue

                stk = [(0, tmaxi, 0, tmaxj, 0)]
                while stk:
                    u0, u1, v0, v1, dep = stk.pop()
                    dc_boxes += 1
                    pi_s = arclen_pos(0, mi, u0, u1, segs, s_tab, L_fund, n_tab, ntab_bits)
                    pj_s = arclen_pos(g, mj, v0, v1, segs, s_tab, L_fund, n_tab, ntab_bits)
                    dsl = pj_s[0] - pi_s[1]
                    dsh = pj_s[1] - pi_s[0]
                    alo = -dsl if dsl < 0 else dsl
                    ahi = -dsh if dsh < 0 else dsh
                    max_a = alo if alo > ahi else ahi
                    min_a = 0 if (dsl <= 0 <= dsh) else (alo if alo < ahi else ahi)
                    if max_a < pi_r_lo or (L_tot[1] - min_a) < pi_r_lo:
                        continue

                    boi, ru, ru2 = eval_p_fast(cfi, u0, u1)
                    boj, rv, rv2 = eval_p_fast(cfj, v0, v1)
                    dxl = boj[0][0] - boi[0][1]
                    dxh = boj[0][1] - boi[0][0]
                    dyl = boj[1][0] - boi[1][1]
                    dyh = boj[1][1] - boi[1][0]
                    dzl = boj[2][0] - boi[2][1]
                    dzh = boj[2][1] - boi[2][0]
                    mx0 = 0 if (dxl <= 0 <= dxh) else (-dxh if dxh < 0 else dxl)
                    my0 = 0 if (dyl <= 0 <= dyh) else (-dyh if dyh < 0 else dyl)
                    mz0 = 0 if (dzl <= 0 <= dzh) else (-dzh if dzh < 0 else dzl)
                    if ((mx0 * mx0 + my0 * my0 + mz0 * mz0) >> 52) > four_r2_hi:
                        continue

                    ve_i, ae_i = eval_va_from_b(boi, ru, ru2)
                    ve_j, ae_j = eval_va_from_b(boj, rv, rv2)
                    d_e = ((dxl, dxh), (dyl, dyh), (dzl, dzh))
                    dc = (
                        (boj[0][2] - boi[0][3], boj[0][3] - boi[0][2]),
                        (boj[1][2] - boi[1][3], boj[1][3] - boi[1][2]),
                        (boj[2][2] - boi[2][3], boj[2][3] - boi[2][2]),
                    )
                    dist2_c = v_n2(dc)
                    d_dot_vi = v_dot(d_e, ve_i)
                    d_dot_vj = v_dot(d_e, ve_j)
                    mvi = -d_dot_vi[0] if -d_dot_vi[0] > d_dot_vi[1] else d_dot_vi[1]
                    mvj = -d_dot_vj[0] if -d_dot_vj[0] > d_dot_vj[1] else d_dot_vj[1]
                    if dist2_c[0] - 2 * (-((-(mvi * ru)) >> 52)) - 2 * (-((-(mvj * rv)) >> 52)) > four_r2_hi:
                        continue

                    if not (d_dot_vi[0] <= 0 <= d_dot_vi[1]) or not (d_dot_vj[0] <= 0 <= d_dot_vj[1]):
                        continue
                    vic = ((boi[0][4], boi[0][5]), (boi[1][4], boi[1][5]), (boi[2][4], boi[2][5]))
                    vjc = ((boj[0][4], boj[0][5]), (boj[1][4], boj[1][5]), (boj[2][4], boj[2][5]))
                    f1c = v_dot(dc, vic)
                    df1_du = iv_sub(v_dot(d_e, ae_i), v_n2(ve_i))
                    df1_dv = v_dot(ve_j, ve_i)
                    m1u = -df1_du[0] if -df1_du[0] > df1_du[1] else df1_du[1]
                    m1v = -df1_dv[0] if -df1_dv[0] > df1_dv[1] else df1_dv[1]
                    r1 = (-((-(m1u * ru)) >> 52)) + (-((-(m1v * rv)) >> 52))
                    if f1c[0] - r1 > 0 or f1c[1] + r1 < 0:
                        continue

                    f2c = v_dot(dc, vjc)
                    df2_dv = iv_add(v_n2(ve_j), v_dot(d_e, ae_j))
                    m2v = -df2_dv[0] if -df2_dv[0] > df2_dv[1] else df2_dv[1]
                    r2 = (-((-(m1v * ru)) >> 52)) + (-((-(m2v * rv)) >> 52))
                    if f2c[0] - r2 > 0 or f2c[1] + r2 < 0:
                        continue

                    # Exact 2nd-order backward-Taylor doubly-critical lower bound
                    q_uu = -df1_du[0] if df1_du[0] < 0 else 0
                    q_vv = df2_dv[1] if df2_dv[1] > 0 else 0
                    rurv_hi = -((-(ru * rv)) >> 52)
                    sub_hi = (
                        (-((-(q_uu * ru2)) >> 52))
                        + (-((-(q_vv * rv2)) >> 52))
                        + 2 * (-((-(m1v * rurv_hi)) >> 52))
                    )
                    if dist2_c[0] - sub_hi > four_r2_hi:
                        continue

                    require(dep < 24, f"doubly-critical certification failed at ({mi},{g},{mj})")
                    if ((u1 - u0) << ei) >= ((v1 - v0) << ej):
                        um = (u0 + u1) >> 1
                        stk.append((u0, um, v0, v1, dep + 1))
                        stk.append((um, u1, v0, v1, dep + 1))
                    else:
                        vm = (v0 + v1) >> 1
                        stk.append((u0, u1, v0, vm, dep + 1))
                        stk.append((u0, u1, vm, v1, dep + 1))
    return dc_boxes


def certify_trefoil_topology(K: int, segs, all_flat, aabb, pi_iv, L_fund, L_tot, s_tab, n_tab: int, ntab_bits: int, cbox):
    cross_mi = parse_bounded_int(get_req(cbox, "mi", "crossing_box"), 0, K - 1, "crossing_box.mi")
    cross_g = parse_bounded_int(get_req(cbox, "g", "crossing_box"), 3, 3, "crossing_box.g")
    cross_mj = parse_bounded_int(get_req(cbox, "mj", "crossing_box"), 0, K - 1, "crossing_box.mj")
    require(cross_mi == cross_mj, "Q[3]-axis crossing must have mi == mj")
    ua_r = parse_rat(get_req(cbox, "ua", "crossing_box"), "crossing_box.ua")
    ub_r = parse_rat(get_req(cbox, "ub", "crossing_box"), "crossing_box.ub")
    va_r = parse_rat(get_req(cbox, "va", "crossing_box"), "crossing_box.va")
    vb_r = parse_rat(get_req(cbox, "vb", "crossing_box"), "crossing_box.vb")
    require(Fraction(0) <= ua_r < ub_r <= Fraction(1) and Fraction(0) <= va_r < vb_r <= Fraction(1), "crossing box out of [0,1]")
    require(ua_r == va_r and ub_r == vb_r, "Q[3]-axis crossing box must be symmetric [ua,ub]^2")

    # Step 1: Planar immersion + planar curvature kappa_2d upper bound
    max_k2d_sq = 0
    for m in range(K):
        e, tmax, cf = all_flat[0][m]
        step = tmax >> 5  # 32 dyadic subintervals per segment
        require(step > 0, "topo step underflow")
        for r_i in range(32):
            bo, rr, rr2 = eval_p_fast(cf, r_i * step, (r_i + 1) * step)
            ve, ae = eval_va_from_b(bo, rr, rr2)
            v2d = iv_add(iv_sqr(ve[0]), iv_sqr(ve[1]))
            require(v2d[0] > 0, f"planar immersion failed on seg {m}")
            cross2d = iv_sub(iv_mul(ve[0], ae[1]), iv_mul(ve[1], ae[0]))
            k2d_sq = iv_div(iv_sqr(cross2d), iv_mul(v2d, iv_sqr(v2d)))
            if k2d_sq[1] > max_k2d_sq:
                max_k2d_sq = k2d_sq[1]
    k2d_max = sqrt_ce(max_k2d_sq)
    require(k2d_max > 0, "invalid planar curvature")
    safe_3d_arc = iv_div(pi_iv, (k2d_max, k2d_max))[0]

    # Step 2: Unique transverse over-crossing inside B* via Poincare-Miranda + Banach contraction
    e1, tmax1, cf1 = all_flat[0][cross_mi]
    e2, tmax2, cf2 = all_flat[cross_g][cross_mj]
    ua_iv = iv_from_rat(ua_r)
    ub_iv = iv_from_rat(ub_r)
    va_iv = iv_from_rat(va_r)
    vb_iv = iv_from_rat(vb_r)
    t_ua = ua_iv[0] >> e1
    t_ub = (ub_iv[1] + ((1 << e1) - 1)) >> e1
    t_va = va_iv[0] >> e2
    t_vb = (vb_iv[1] + ((1 << e2) - 1)) >> e2
    require(0 <= t_ua < t_ub <= tmax1 and 0 <= t_va < t_vb <= tmax2, "scaled crossing box invalid")

    bo1, r1, r1_2 = eval_p_fast(cf1, t_ua, t_ub)
    ve1, _ = eval_va_from_b(bo1, r1, r1_2)
    bo2, r2, r2_2 = eval_p_fast(cf2, t_va, t_vb)
    ve2, _ = eval_va_from_b(bo2, r2, r2_2)
    dz = iv_sub((bo1[2][0], bo1[2][1]), (bo2[2][0], bo2[2][1]))
    require(dz[0] > 0, "crossing box does not certify strict over-crossing dz > 0")

    detJ = iv_neg(iv_sub(iv_mul(ve1[0], ve2[1]), iv_mul(ve1[1], ve2[0])))
    require(detJ[0] > 0 or detJ[1] < 0, "crossing box Jacobian may be singular")

    j11 = (bo1[0][4] + bo1[0][5]) >> 1
    j12 = -((bo2[0][4] + bo2[0][5]) >> 1)
    j21 = (bo1[1][4] + bo1[1][5]) >> 1
    j22 = -((bo2[1][4] + bo2[1][5]) >> 1)
    detc = fl52(j11 * j22 - j12 * j21)
    require(detc != 0, "preconditioner singular")
    M11 = (div_fl(j22, detc), div_fl(j22, detc))
    M12 = (div_fl(-j12, detc), div_fl(-j12, detc))
    M21 = (div_fl(-j21, detc), div_fl(-j21, detc))
    M22 = (div_fl(j11, detc), div_fl(j11, detc))
    detM = iv_sub(iv_mul(M11, M22), iv_mul(M12, M21))
    require(detM[0] > 0 or detM[1] < 0, "preconditioner M not invertible")

    # Certify global uniqueness on B* via Banach contraction ||I - M * J(B*)||_inf < 1
    J11, J12, J21, J22 = ve1[0], iv_neg(ve2[0]), ve1[1], iv_neg(ve2[1])
    A11 = iv_add(iv_mul(M11, J11), iv_mul(M12, J21))
    A12 = iv_add(iv_mul(M11, J12), iv_mul(M12, J22))
    A21 = iv_add(iv_mul(M21, J11), iv_mul(M22, J21))
    A22 = iv_add(iv_mul(M21, J12), iv_mul(M22, J22))
    E11 = iv_sub((ONE, ONE), A11)
    E22 = iv_sub((ONE, ONE), A22)
    row1 = max(abs(E11[0]), abs(E11[1])) + max(abs(A12[0]), abs(A12[1]))
    row2 = max(abs(A21[0]), abs(A21[1])) + max(abs(E22[0]), abs(E22[1]))
    require(row1 < ONE and row2 < ONE, "Banach uniqueness ||I - M*J(B*)||_inf < 1 failed")

    # Poincare-Miranda sign conditions on all 4 edges of B* via exact MVF (cancels M*J wrapping)
    uc_m = (t_ua + t_ub) >> 1
    vc_m = (t_va + t_vb) >> 1
    ru_b = max(t_ub - uc_m, uc_m - t_ua)
    rv_b = max(t_vb - vc_m, vc_m - t_va)

    def eval_F_pt(u_pt, v_pt):
        b1, _, _ = eval_p_fast(cf1, u_pt, u_pt)
        b2, _, _ = eval_p_fast(cf2, v_pt, v_pt)
        fx = iv_sub((b1[0][0], b1[0][1]), (b2[0][0], b2[0][1]))
        fy = iv_sub((b1[1][0], b1[1][1]), (b2[1][0], b2[1][1]))
        return iv_add(iv_mul(M11, fx), iv_mul(M12, fy)), iv_add(iv_mul(M21, fx), iv_mul(M22, fy))

    F1_Lc, _ = eval_F_pt(t_ua, vc_m)
    F1_Rc, _ = eval_F_pt(t_ub, vc_m)
    _, F2_Bc = eval_F_pt(uc_m, t_va)
    _, F2_Tc = eval_F_pt(uc_m, t_vb)
    F1_L = iv_add(F1_Lc, iv_mul(A12, (-rv_b, rv_b)))
    F1_R = iv_add(F1_Rc, iv_mul(A12, (-rv_b, rv_b)))
    F2_B = iv_add(F2_Bc, iv_mul(A21, (-ru_b, ru_b)))
    F2_T = iv_add(F2_Tc, iv_mul(A21, (-ru_b, ru_b)))
    require(F1_L[1] < 0 and F1_R[0] > 0 and F2_B[1] < 0 and F2_T[0] > 0, "Poincare-Miranda failed on B*")

    # Step 3: Global xy-crossing exclusion outside B* (using D_3 symmetry g in {0,1,2,3,5})
    topo_boxes = 0
    for g in (0, 1, 2, 3, 5):
        sym_tri = g != 2
        for mi in range(K):
            bi = aabb[0][mi]
            ei, tmaxi, cfi = all_flat[0][mi]
            for mj in range(mi if sym_tri else 0, K):
                bj = aabb[g][mj]
                if bj[0][0] > bi[0][1] or bi[0][0] > bj[0][1] or bj[1][0] > bi[1][1] or bi[1][0] > bj[1][1]:
                    continue
                ej, tmaxj, cfj = all_flat[g][mj]
                is_cross = (mi == cross_mi and g == cross_g and mj == cross_mj)
                stk = [(0, tmaxi, 0, tmaxj, 0)]
                while stk:
                    u0, u1, v0, v1, dep = stk.pop()
                    topo_boxes += 1
                    if is_cross and u0 >= t_ua and u1 <= t_ub and v0 >= t_va and v1 <= t_vb:
                        continue
                    pi_s = arclen_pos(0, mi, u0, u1, segs, s_tab, L_fund, n_tab, ntab_bits)
                    pj_s = arclen_pos(g, mj, v0, v1, segs, s_tab, L_fund, n_tab, ntab_bits)
                    dsl = pj_s[0] - pi_s[1]
                    dsh = pj_s[1] - pi_s[0]
                    alo = -dsl if dsl < 0 else dsl
                    ahi = -dsh if dsh < 0 else dsh
                    max_a = alo if alo > ahi else ahi
                    min_a = 0 if (dsl <= 0 <= dsh) else (alo if alo < ahi else ahi)
                    if max_a < safe_3d_arc or (L_tot[1] - min_a) < safe_3d_arc:
                        continue
                    boi, _, _ = eval_p_fast(cfi, u0, u1)
                    boj, _, _ = eval_p_fast(cfj, v0, v1)
                    if boj[0][0] > boi[0][1] or boi[0][0] > boj[0][1] or boj[1][0] > boi[1][1] or boi[1][0] > boj[1][1]:
                        continue
                    require(dep < 24, f"uncertified xy-crossing at (0,{mi})x({g},{mj})")
                    if ((u1 - u0) << ei) >= ((v1 - v0) << ej):
                        um = (u0 + u1) >> 1
                        stk.append((u0, um, v0, v1, dep + 1))
                        stk.append((um, u1, v0, v1, dep + 1))
                    else:
                        vm = (v0 + v1) >> 1
                        stk.append((u0, u1, v0, vm, dep + 1))
                        stk.append((u0, u1, vm, v1, dep + 1))
    return topo_boxes, dz[0], max(row1, row2)


def verify_cert_obj(cert, run_dc: bool = True, run_topo: bool = True):
    require(isinstance(cert, dict), "root must be JSON object")
    require(get_req(cert, "schema_version", "root") == "c22c_ub_cert_v1", "invalid schema_version")
    require(get_req(cert, "world_record_id", "root") == "WR_84", "invalid world_record_id")
    require(get_req(cert, "constant", "root") == "C_22c", "invalid constant")
    require(get_req(cert, "direction", "root") == "UB", "invalid direction")
    require(get_req(cert, "unconditional", "root") is True, "WR #84 C_22c UB must have unconditional == true")

    sota = get_req(cert, "sota_reference", "root")
    sota_sha = hashlib.sha256(canonical_json_str(sota).encode("utf-8")).hexdigest()
    require(sota_sha == PINNED_SOTA_SHA256, "sota_reference SHA-256 mismatch")

    sota_main = parse_rat(get_req(sota, "live_main_sota_ub", "sota"), "sota.main")
    sota_pr1087 = parse_rat(get_req(sota, "live_pr1087_sota_ub", "sota"), "sota.pr1087")
    sota_pr1107 = parse_rat(get_req(sota, "live_pr1107_sota_ub", "sota"), "sota.pr1107")

    params = get_req(cert, "parameters", "root")
    r_cert_rat = parse_rat(get_req(params, "r_cert", "parameters"), "parameters.r_cert")
    require(Fraction(0) < r_cert_rat <= Fraction(1), "r_cert out of (0, 1]")
    claimed_ub = parse_rat(get_req(params, "claimed_ub", "parameters"), "parameters.claimed_ub")
    require(claimed_ub < sota_pr1107 < sota_pr1087 < sota_main, "claimed_ub does not strictly beat live main and open PRs")

    n_tab = parse_bounded_int(get_req(params, "arclength_n_tab", "parameters"), 8, 256, "parameters.arclength_n_tab")
    sub_per = parse_bounded_int(get_req(params, "arclength_sub_per_tab", "parameters"), 1, 64, "parameters.arclength_sub_per_tab")

    K, pi_iv, segs, all_segs, all_flat = build_curve(params, get_req(cert, "curve_params_rat", "root"))
    r_cert_iv = iv_from_rat(r_cert_rat)

    # [1/4] Arclength + claimed_ub check (strict rational comparison L_hi / r_cert <= claimed_ub)
    L_fund, L_tot, s_tab, ntab_bits = certify_arclength(K, segs, all_flat, n_tab, sub_per)
    rop_iv = iv_div(L_tot, r_cert_iv)
    require(Fraction(L_tot[1], ONE) / r_cert_rat <= claimed_ub, "certified L_hi / r_cert exceeds claimed_ub")
    require(Fraction(rop_iv[1], ONE) <= claimed_ub, "certified interval ropelength exceeds claimed_ub")

    # [2/4] Curvature
    k_boxes, max_k2_hi = certify_curvature(K, segs, all_flat, r_cert_iv)

    # Precompute 3D AABB for all 6*K segments
    aabb = [
        [
            tuple((bo[d][0], bo[d][1]) for d in range(3))
            for bo in [eval_p_fast(all_flat[g][m][2], 0, all_flat[g][m][1])[0] for m in range(K)]
        ]
        for g in range(6)
    ]

    # [3/4] Doubly-critical distance
    dc_boxes = 0
    if run_dc:
        dc_boxes = certify_doubly_critical(K, segs, all_flat, aabb, pi_iv, r_cert_iv, L_fund, L_tot, s_tab, n_tab, ntab_bits)

    # [4/4] Trefoil topology
    topo_boxes = 0
    dz_lo = 0
    banach_hi = 0
    if run_topo:
        cbox = get_req(params, "crossing_box", "parameters")
        topo_boxes, dz_lo, banach_hi = certify_trefoil_topology(K, segs, all_flat, aabb, pi_iv, L_fund, L_tot, s_tab, n_tab, ntab_bits, cbox)

    return {
        "sota_sha": sota_sha,
        "K": K,
        "L_lo": L_tot[0],
        "L_hi": L_tot[1],
        "rop_hi": rop_iv[1],
        "r_cert": r_cert_rat,
        "claimed_ub": claimed_ub,
        "sota_main": sota_main,
        "sota_pr1107": sota_pr1107,
        "gain_main": sota_main - claimed_ub,
        "gain_pr1107": sota_pr1107 - claimed_ub,
        "k_boxes": k_boxes,
        "max_k_hi": sqrt_ce(max_k2_hi),
        "dc_boxes": dc_boxes,
        "topo_boxes": topo_boxes,
        "dz_lo": dz_lo,
        "banach_hi": banach_hi,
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
    expect_reject("NC-01_float_literal", lambda: strict_json_loads('{"x": 32.7429}'))
    expect_reject("NC-02_sci_notation", lambda: strict_json_loads('{"x": 1e-8}'))
    expect_reject("NC-03_nan_token", lambda: strict_json_loads('{"x": NaN}'))
    expect_reject("NC-04_nested_dup_key", lambda: strict_json_loads('{"a": {"k": 1, "k": 2}}'))
    expect_reject("NC-05_invalid_unicode", lambda: strict_json_loads('{"s": "\\uZZZZ"}'))
    expect_reject("NC-06_lone_surrogate", lambda: strict_json_loads('{"s": "\\uD800"}'))
    expect_reject("NC-07_non_ascii_digit", lambda: parse_rat("\u0661/2", "nc07"))
    expect_reject("NC-08_superscript_digit", lambda: parse_rat("\u00b2/3", "nc08"))

    c = copy.deepcopy(base_cert); c["unconditional"] = False
    expect_reject("NC-09_forged_unconditional_false", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["sota_reference"]["live_pr1107_sota_ub"] = "40/1"
    expect_reject("NC-10_forged_sota_pin", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["parameters"]["claimed_ub"] = "33/1"
    expect_reject("NC-11_claimed_ub_not_beating_pr1107", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["parameters"]["pi_enclosure_raw"] = ["14148475504056882", "14148475504056883"]
    expect_reject("NC-12_forged_pi_enclosure", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["curve_params_rat"][6 * 232] = "-1/100"
    expect_reject("NC-13_negative_bezier_handle", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["parameters"]["claimed_ub"] = "32742935090/1000000000"
    expect_reject("NC-14_overclaimed_ropelength_ub", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["parameters"]["r_cert"] = "1/1"
    expect_reject("NC-15_inflated_r_cert_breaks_curvature", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["curve_params_rat"][0] = "1/10"
    expect_reject("NC-16_perturbed_knot_breaks_curvature", lambda: verify_cert_obj(c))

    # NC-17: scale curve inward by 99/100 on all coordinates/handles -> breaks DC self-distance!
    c = copy.deepcopy(base_cert)
    c["parameters"]["claimed_ub"] = "32742935110/1000000000"
    c["parameters"]["r_cert"] = "999/1000"
    # Move knot 117's z-coordinate closer to 0 (from ~1.02 to ~0.95) -> distance < 2*r_cert at crossing!
    idx_117_z = 3 + 6 * (117 - 1) + 2
    c["curve_params_rat"][idx_117_z] = "9/10"
    expect_reject("NC-17_dc_or_curv_violation", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["parameters"]["crossing_box"]["g"] = 2
    expect_reject("NC-18_wrong_crossing_symmetry_g", lambda: verify_cert_obj(c, run_dc=False))

    c = copy.deepcopy(base_cert); c["parameters"]["crossing_box"]["ua"] = "0/256"; c["parameters"]["crossing_box"]["ub"] = "1/256"; c["parameters"]["crossing_box"]["va"] = "0/256"; c["parameters"]["crossing_box"]["vb"] = "1/256"
    expect_reject("NC-19_shifted_crossing_box_fails_pm", lambda: verify_cert_obj(c, run_dc=False))

    c = copy.deepcopy(base_cert); c["parameters"]["segments_per_sixth"] = 10**40
    expect_reject("NC-20_huge_int_bounds", lambda: verify_cert_obj(c))

    return 20


def main() -> int:
    cert_path = Path(sys.argv[1]) if len(sys.argv) >= 2 else Path(__file__).resolve().parent / "c22c_ub_cert.json"
    try:
        sha256_self_test()
        raw_bytes = cert_path.read_bytes()
        cert_sha = hashlib.sha256(raw_bytes).hexdigest()
        text = raw_bytes.decode("utf-8")
        cert = strict_json_loads(text)
        res = verify_cert_obj(cert)
        nc_passed = run_negative_controls(cert)

        print("C_22c UB INDEPENDENT VERIFICATION")
        print(f"CERT_SHA256: {cert_sha}")
        print(f"SOTA_PIN_SHA256: {res['sota_sha']}")
        print("UNCONDITIONAL: true")
        print(f"CURVE: deg=3 K={res['K']} total_segs={6 * res['K']} scale_bits=52")
        print(f"ARCLENGTH_ENCLOSURE: [{fmt_fixed(res['L_lo'], 12, False)}, {fmt_fixed(res['L_hi'], 12, True)}]")
        print(f"CERTIFIED_BOXES: curv={res['k_boxes']} dc={res['dc_boxes']} topo={res['topo_boxes']}")
        print(f"MAX_CURVATURE_HI: {fmt_fixed(res['max_k_hi'], 12, True)}")
        print(f"TOPO_CROSSING: dz_lo={fmt_fixed(res['dz_lo'], 6, False)} banach_inf_hi={fmt_fixed(res['banach_hi'], 6, True)}")
        print(f"R_CERT: {res['r_cert'].numerator}/{res['r_cert'].denominator}")
        print(f"CERTIFIED_ROP_HI: {fmt_fixed(res['rop_hi'], 12, True)}")
        print(f"CLAIMED_UB: {res['claimed_ub'].numerator}/{res['claimed_ub'].denominator}")
        print(f"CLAIMED_UB_DEC10: {format_decimal_trunc(res['claimed_ub'], 10)}")
        print(f"SOTA_MAIN_UB: {res['sota_main'].numerator}/{res['sota_main'].denominator}")
        print(f"SOTA_PR1107_UB: {res['sota_pr1107'].numerator}/{res['sota_pr1107'].denominator}")
        print(f"GAIN_VS_MAIN: {res['gain_main'].numerator}/{res['gain_main'].denominator}")
        print(f"GAIN_VS_PR1107: {res['gain_pr1107'].numerator}/{res['gain_pr1107'].denominator}")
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
