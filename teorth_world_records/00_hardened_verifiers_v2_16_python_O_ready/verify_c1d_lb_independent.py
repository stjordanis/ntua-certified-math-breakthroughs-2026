#!/usr/bin/env python3
"""Independent zero-float verifier (Engine 1: pure Python stdlib) for WR #75 (C_1d LB).

Certifies C_1d >= 1000000000093 / 750000000000 = 4/3 + 1.240e-10 (+14.81% above
[Kir2026b] SOTA 1000000000081 / 750000000000 = 4/3 + 1.080e-10, MIT), conditional on
[Tom2026] Proposition 6.12 (Apache-2.0 v13 GitHub / CC-BY-4.0 Zenodo
doi:10.5281/zenodo.23715661, part 000 SHA-256
fcab49afcbbfce900a814dd97828755bf3546645740d0d251f37f5171f79e30b, header LF
SHA-256 731167e8c8e8236e8fd611fb93341dce31c44076e3c89527c69e9c47940c6987).

Mathematical upgrades over [Kir2026b]:
  1. Constant-Sign Quartic Chebyshev Lemma (10240 -> 5120, exact 2x saving).
  2. Symmetric Interior Trimming [-a_trim, a_trim] (a_trim = 239/500, guaranteed
     inner mass M_a = 1/4 - 2*(1 - 2*a_trim) = 81/500, shrinking the uncentered
     exponential factor from exp(pi |Im p'|) to exp(2 pi a_trim |Im p'|)).
  3. 124 Type-E excluded primary arcs (j = 66..189) via exact chord-bounded
     density-cap-2 piecewise-linear bathtub integration.
  4. Selective bottleneck ellipse refinement (180 active primary x 864 current
     = 155,520 active pairs against 1,792 older boxes across all 25 Tomar tiles).

Zero floats, zero decimal, zero math module, zero assert, zero external deps.
"""

import copy
import hashlib
import sys
from fractions import Fraction
from pathlib import Path

MAX_JSON_DEPTH = 64
MAX_INT_DIGITS = 2000
MAX_RAT_LEN = 4096

PINNED_TOMAR_UPSTREAM_SHA256 = "9f46ece8e416624e22b89214557aeb4631dd6add24a8731322ac329ba1105ca7"
PINNED_PART_000_SHA256 = "fcab49afcbbfce900a814dd97828755bf3546645740d0d251f37f5171f79e30b"
PINNED_HEADER_LF_SHA256 = "731167e8c8e8236e8fd611fb93341dce31c44076e3c89527c69e9c47940c6987"
PINNED_KIR2026B_SOTA = Fraction(1000000000081, 750000000000)

S_BITS = 64
S = 1 << S_BITS
T_R = 1000000
T_R3 = T_R * T_R * T_R


class VerificationError(Exception):
    pass


def fail(msg: str) -> None:
    raise VerificationError(msg)


# ---------------------------------------------------------------------------
# Exact Integer Primitives (Zero float, zero math import)
# ---------------------------------------------------------------------------

def floor_div(a: int, b: int) -> int:
    if b <= 0:
        fail("floor_div requires positive denominator")
    return a // b


def ceil_div(a: int, b: int) -> int:
    if b <= 0:
        fail("ceil_div requires positive denominator")
    return (a + b - 1) // b


def isqrt_floor(n: int) -> int:
    if n < 0:
        fail("isqrt_floor negative input")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            break
        x = y
    while x * x > n:
        x -= 1
    while (x + 1) * (x + 1) <= n:
        x += 1
    return x


def isqrt_ceil(n: int) -> int:
    r = isqrt_floor(n)
    return r if r * r == n else r + 1


# ---------------------------------------------------------------------------
# Strict Zero-Float RFC-8259 JSON Parser
# ---------------------------------------------------------------------------

class StrictJsonParser:
    def __init__(self, text: str) -> None:
        self.s = text
        self.n = len(text)
        self.i = 0

    def skip_ws(self) -> None:
        s, n, i = self.s, self.n, self.i
        while i < n and s[i] in " \t\r\n":
            i += 1
        self.i = i

    def parse(self):
        self.skip_ws()
        val = self.parse_value(0)
        self.skip_ws()
        if self.i != self.n:
            fail("JSON trailing tokens")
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
        fail(f"JSON unexpected character: {ch!r}")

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
        if self.s[self.i] != '"':
            fail("JSON expected quote")
        self.i += 1
        out = []
        s, n = self.s, self.n
        while self.i < n:
            ch = s[self.i]
            self.i += 1
            if ch == '"':
                return "".join(out)
            o = ord(ch)
            if o < 0x20:
                fail("JSON unescaped control char")
            if 0xD800 <= o <= 0xDFFF:
                fail("JSON raw surrogate in string")
            if ch == "\\":
                if self.i >= n:
                    fail("JSON truncated escape")
                esc = s[self.i]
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
                        if self.i + 2 > n or s[self.i : self.i + 2] != "\\u":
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
                out.append(ch)
        fail("JSON unterminated string")

    def parse_integer(self) -> int:
        s, n = self.s, self.n
        start = self.i
        if s[self.i] == "-":
            self.i += 1
            if self.i >= n:
                fail("JSON trailing minus")
        if s[self.i] == "0":
            self.i += 1
            if self.i < n and ("0" <= s[self.i] <= "9"):
                fail("JSON leading zero")
        elif "1" <= s[self.i] <= "9":
            while self.i < n and ("0" <= s[self.i] <= "9"):
                self.i += 1
        else:
            fail("JSON invalid number")
        if self.i < n and s[self.i] in ".eE":
            fail("JSON floats and scientific notation are strictly forbidden")
        tok = s[start : self.i]
        digs = tok[1:] if tok[0] == "-" else tok
        if len(digs) > MAX_INT_DIGITS:
            fail("JSON integer exceeds digit cap")
        return int(tok)

    def parse_array(self, depth: int) -> list:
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
            ch = self.s[self.i]
            if ch == "]":
                self.i += 1
                return arr
            if ch == ",":
                self.i += 1
            else:
                fail("JSON expected ',' or ']'")

    def parse_object(self, depth: int) -> dict:
        self.i += 1
        self.skip_ws()
        obj = {}
        if self.i < self.n and self.s[self.i] == "}":
            self.i += 1
            return obj
        while True:
            self.skip_ws()
            if self.i >= self.n or self.s[self.i] != '"':
                fail("JSON expected object key")
            key = self.parse_string()
            if key in obj:
                fail(f"JSON duplicate key: {key}")
            self.skip_ws()
            if self.i >= self.n or self.s[self.i] != ":":
                fail("JSON expected ':'")
            self.i += 1
            obj[key] = self.parse_value(depth)
            self.skip_ws()
            if self.i >= self.n:
                fail("JSON unterminated object")
            ch = self.s[self.i]
            if ch == "}":
                self.i += 1
                return obj
            if ch == ",":
                self.i += 1
            else:
                fail("JSON expected ',' or '}'")


def strict_json_loads(text: str):
    return StrictJsonParser(text).parse()


def canonical_json_str(val) -> str:
    if isinstance(val, bool):
        return "true" if val else "false"
    if val is None:
        return "null"
    if isinstance(val, int):
        return str(val)
    if isinstance(val, str):
        out = ['"']
        for ch in val:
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
    if isinstance(val, list):
        return "[" + ",".join(canonical_json_str(x) for x in val) + "]"
    if isinstance(val, dict):
        items = []
        for k in sorted(val.keys()):
            items.append(canonical_json_str(k) + ":" + canonical_json_str(val[k]))
        return "{" + ",".join(items) + "}"
    fail("canonical_json_str unsupported type")


# ---------------------------------------------------------------------------
# Strict Type & Rational Parsers (ASCII-only digits, bounded ints)
# ---------------------------------------------------------------------------

def require_dict(v, name: str) -> dict:
    if not isinstance(v, dict):
        fail(f"{name} must be object")
    return v


def require_list(v, name: str) -> list:
    if not isinstance(v, list):
        fail(f"{name} must be array")
    return v


def require_str(v, name: str) -> str:
    if not isinstance(v, str):
        fail(f"{name} must be string")
    return v


def require_bool(v, name: str) -> bool:
    if not isinstance(v, bool):
        fail(f"{name} must be bool")
    return v


def parse_bounded_int(v, lo: int, hi: int, name: str) -> int:
    if isinstance(v, bool) or not isinstance(v, int):
        fail(f"{name} must be exact integer")
    if v < lo or v > hi:
        fail(f"{name} out of bounds [{lo}, {hi}]")
    return v


def parse_ascii_uint(s: str, name: str) -> int:
    if not s or not (s.isascii() and s.isdigit()):
        fail(f"{name} must contain ASCII digits only")
    if len(s) > MAX_INT_DIGITS:
        fail(f"{name} exceeds integer digit cap")
    return int(s)


def parse_rat(v, name: str) -> Fraction:
    s = require_str(v, name)
    if not s or len(s) > MAX_RAT_LEN:
        fail(f"{name} invalid rational string length")
    neg = False
    body = s
    if body[0] == "-":
        neg = True
        body = body[1:]
    if not body:
        fail(f"{name} empty rational body")
    if "/" in body:
        parts = body.split("/")
        if len(parts) != 2:
            fail(f"{name} malformed fraction")
        num = parse_ascii_uint(parts[0], name + ".num")
        den = parse_ascii_uint(parts[1], name + ".den")
        if den <= 0:
            fail(f"{name} non-positive denominator")
        return Fraction(-num if neg else num, den)
    if "." in body:
        parts = body.split(".")
        if len(parts) != 2:
            fail(f"{name} malformed decimal string")
        ip = parse_ascii_uint(parts[0], name + ".int")
        fp_s = parts[1]
        fp = parse_ascii_uint(fp_s, name + ".frac")
        scale = 10 ** len(fp_s)
        num = ip * scale + fp
        return Fraction(-num if neg else num, scale)
    num = parse_ascii_uint(body, name + ".int")
    return Fraction(-num if neg else num, 1)


def format_decimal_trunc(q: Fraction, digits: int) -> str:
    sign = "-" if q < 0 else ""
    aq = -q if q < 0 else q
    scaled = (aq.numerator * (10 ** digits)) // aq.denominator
    scale = 10 ** digits
    ip = scaled // scale
    fp = scaled % scale
    return f"{sign}{ip}.{fp:0{digits}d}"


# ---------------------------------------------------------------------------
# Exact Outward-Rounded Binary Fixed-Point Arithmetic (Scale S = 2^64)
# ---------------------------------------------------------------------------

def compute_pi_iv():
    # Machin formula: pi/4 = 4*atan(1/5) - atan(1/239) at guard scale G = 2^96
    G_SHIFT = 32
    G = 1 << (S_BITS + G_SHIFT)

    def atan_inv_iv(q: int, pairs: int):
        # Alternating series: pairs * 2 terms -> end after negative term gives LB,
        # adding one more positive term gives UB.
        q2 = q * q
        qpow = q
        lo = 0
        hi = 0
        for k in range(2 * pairs):
            d = (2 * k + 1) * qpow
            t_lo = floor_div(G, d)
            t_hi = ceil_div(G, d)
            if (k & 1) == 0:
                lo += t_lo
                hi += t_hi
            else:
                lo -= t_hi
                hi -= t_lo
            qpow *= q2
        # Add next positive term (k = 2*pairs) for strict upper bound
        d_next = (4 * pairs + 1) * qpow
        hi += ceil_div(G, d_next)
        return lo, hi

    a5_lo, a5_hi = atan_inv_iv(5, 24)
    a239_lo, a239_hi = atan_inv_iv(239, 9)
    pi_lo_g = 16 * a5_lo - 4 * a239_hi
    pi_hi_g = 16 * a5_hi - 4 * a239_lo
    pi_lo = pi_lo_g >> G_SHIFT
    pi_hi = (pi_hi_g + (1 << G_SHIFT) - 1) >> G_SHIFT
    if not (3 * S < pi_lo < pi_hi < 4 * S and pi_hi - pi_lo <= 2):
        fail("Machin pi enclosure self-test failed")
    return pi_lo, pi_hi


PI_LO, PI_HI = compute_pi_iv()


def rat_to_iv(q: Fraction):
    num = q.numerator * S
    den = q.denominator
    return floor_div(num, den), ceil_div(num, den)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a, b):
    p1 = a[0] * b[0]
    p2 = a[0] * b[1]
    p3 = a[1] * b[0]
    p4 = a[1] * b[1]
    lo = min(p1, p2, p3, p4)
    hi = max(p1, p2, p3, p4)
    return (floor_div(lo, S), ceil_div(hi, S))


def iv_mul_int(a, k: int):
    if k >= 0:
        return (a[0] * k, a[1] * k)
    return (a[1] * k, a[0] * k)


def iv_div_pos(a, b):
    # Requires b[0] > 0
    if b[0] <= 0:
        fail("iv_div_pos non-positive divisor interval")
    lo_num = a[0] * S
    hi_num = a[1] * S
    lo = floor_div(lo_num, b[1]) if a[0] >= 0 else floor_div(lo_num, b[0])
    hi = ceil_div(hi_num, b[0]) if a[1] >= 0 else ceil_div(hi_num, b[1])
    return (lo, hi)


def exp_pos_pt_iv(x: int):
    # Exact enclosure of exp(x / S) for 0 <= x <= 32 * S via argument reduction by 64
    if x < 0 or x > 32 * S:
        fail("exp_pos_pt_iv argument out of bounds")
    u_lo = x >> 6
    u_hi = (x + 63) >> 6
    if u_hi > S:
        fail("exp_pos_pt_iv reduced arg > 1")
    sum_lo = S
    sum_hi = S
    term_lo = S
    term_hi = S
    for k in range(1, 25):
        term_lo = floor_div(term_lo * u_lo, k * S)
        term_hi = ceil_div(term_hi * u_hi, k * S)
        sum_lo += term_lo
        sum_hi += term_hi
    # Remainder <= 2 * u^25 / 25! since u <= 1 < 13
    t25_hi = ceil_div(term_hi * u_hi, 25 * S)
    sum_hi += 2 * t25_hi + 1
    lo, hi = sum_lo, sum_hi
    for _ in range(6):
        lo = floor_div(lo * lo, S)
        hi = ceil_div(hi * hi, S)
    return lo, hi


def exp_pt_iv(x: int):
    if x >= 0:
        return exp_pos_pt_iv(x)
    pos_lo, pos_hi = exp_pos_pt_iv(-x)
    lo = floor_div(S * S, pos_hi)
    hi = ceil_div(S * S, pos_lo)
    return lo, hi


def exp_iv(x_iv):
    # exp is strictly increasing
    lo, _ = exp_pt_iv(x_iv[0])
    _, hi = exp_pt_iv(x_iv[1])
    return (lo, hi)


def cos_sin_pt_iv(x: int):
    # Exact enclosure of (cos(x/S), sin(x/S)) for |x| <= 32 * S via 5 angle halvings
    neg = x < 0
    a = -x if neg else x
    if a > 32 * S:
        fail("cos_sin_pt_iv argument out of bounds")
    u_lo = a >> 5
    u_hi = (a + 31) >> 5
    if u_hi > S:
        fail("cos_sin_pt_iv reduced arg > 1")
    u_iv = (u_lo, u_hi)
    # Alternating series for cos(u) (even m=0..24) and sin(u) (odd m=1..25)
    c_lo, c_hi = S, S
    s_lo, s_hi = 0, 0
    p_lo, p_hi = S, S
    for m in range(1, 26):
        # p_m = p_{m-1} * u / m
        p_lo = floor_div(p_lo * u_lo, m * S)
        p_hi = ceil_div(p_hi * u_hi, m * S)
        if (m & 1) == 1:
            k = (m - 1) >> 1
            if (k & 1) == 0:
                s_lo += p_lo
                s_hi += p_hi
            else:
                s_lo -= p_hi
                s_hi -= p_lo
        else:
            k = m >> 1
            if (k & 1) == 0:
                c_lo += p_lo
                c_hi += p_hi
            else:
                c_lo -= p_hi
                c_hi -= p_lo
    # Remainder bounds: cos ended on +u^24/24! so next term -u^26/26! <= 0 (subtract from lo);
    # sin ended on +u^25/25! so next term -u^27/27! <= 0 (subtract from lo).
    p26_hi = ceil_div(p_hi * u_hi, 26 * S)
    p27_hi = ceil_div(p26_hi * u_hi, 27 * S)
    c_lo -= p26_hi + 1
    s_lo -= p27_hi + 1
    c_iv = (max(-S, c_lo), min(S, c_hi))
    s_iv = (max(-S, s_lo), min(S, s_hi))
    # 5 double-angle steps
    for _ in range(5):
        c2 = iv_mul(c_iv, c_iv)
        s2 = iv_mul(s_iv, s_iv)
        cs = iv_mul(c_iv, s_iv)
        nc = iv_sub(c2, s2)
        ns = (2 * cs[0], 2 * cs[1])
        c_iv = (max(-S, nc[0]), min(S, nc[1]))
        s_iv = (max(-S, ns[0]), min(S, ns[1]))
    if neg:
        s_iv = (-s_iv[1], -s_iv[0])
    return c_iv, s_iv


def cos_sin_iv(x_iv):
    mid = (x_iv[0] + x_iv[1]) >> 1
    rad = (x_iv[1] - x_iv[0] + 1) >> 1
    c_iv, s_iv = cos_sin_pt_iv(mid)
    c_out = (max(-S, c_iv[0] - rad), min(S, c_iv[1] + rad))
    s_out = (max(-S, s_iv[0] - rad), min(S, s_iv[1] + rad))
    return c_out, s_out


def eval_sinc_complex_iv(x_iv, y_iv):
    # S(z) = sin(pi * z) / (pi * z), z = x + i*y with x_iv[0] > 0
    pi_iv = (PI_LO, PI_HI)
    px = iv_mul(pi_iv, x_iv)
    py = iv_mul(pi_iv, y_iv)
    c_px, s_px = cos_sin_iv(px)
    ep = exp_iv(py)
    em = exp_iv((-py[1], -py[0]))
    cosh_py = (floor_div(ep[0] + em[0], 2), ceil_div(ep[1] + em[1], 2))
    sinh_py = (floor_div(ep[0] - em[1], 2), ceil_div(ep[1] - em[0], 2))
    num_re = iv_mul(s_px, cosh_py)
    num_im = iv_mul(c_px, sinh_py)
    # Multiply by conj(pi*z) = px - i*py
    tot_re = iv_add(iv_mul(num_re, px), iv_mul(num_im, py))
    tot_im = iv_sub(iv_mul(num_im, px), iv_mul(num_re, py))
    denom = iv_add(iv_mul(px, px), iv_mul(py, py))
    return iv_div_pos(tot_re, denom), iv_div_pos(tot_im, denom)


def angle_turn_iv(num: int, den: int):
    # 2 * pi * num / den
    lo = floor_div(2 * PI_LO * num, den)
    hi = ceil_div(2 * PI_HI * num, den)
    return (lo, hi)


def check_ellipse_coverage(cx_q: Fraction, cy_q: Fraction, rx_q: Fraction, ry_q: Fraction,
                           boxes: list, box_scale: int, label: str) -> None:
    if rx_q <= 0 or ry_q <= 0:
        fail(f"{label}: non-positive ellipse radii")
    N = len(boxes)
    if N <= 0 or (N % 4) != 0:
        fail(f"{label}: box count must be positive multiple of 4")
    cx_iv = rat_to_iv(cx_q)
    cy_iv = rat_to_iv(cy_q)
    rx_iv = rat_to_iv(rx_q)
    ry_iv = rat_to_iv(ry_q)
    # Precompute endpoints 0..N
    xs = []
    ys = []
    for k in range(N + 1):
        c_iv, s_iv = cos_sin_iv(angle_turn_iv(k, N))
        xs.append(iv_add(cx_iv, iv_mul(rx_iv, c_iv)))
        ys.append(iv_add(cy_iv, iv_mul(ry_iv, s_iv)))
    for k in range(N):
        b = boxes[k]
        x, X, y, Y = b
        if x <= 0 or x > X or y > Y:
            fail(f"{label}[{k}]: invalid box coordinates")
        # Exact scaled integer bounds of box (floor for lower check, ceil for upper check):
        # Need x/DEN <= min(xs[k][0], xs[k+1][0])/S and max(xs[k][1], xs[k+1][1])/S <= X/DEN
        x_lo_req = min(xs[k][0], xs[k + 1][0])
        x_hi_req = max(xs[k][1], xs[k + 1][1])
        y_lo_req = min(ys[k][0], ys[k + 1][0])
        y_hi_req = max(ys[k][1], ys[k + 1][1])
        if x * S > x_lo_req * box_scale:
            fail(f"{label}[{k}]: x lower bound misses ellipse arc")
        if x_hi_req * box_scale > X * S:
            fail(f"{label}[{k}]: X upper bound misses ellipse arc")
        if y * S > y_lo_req * box_scale:
            fail(f"{label}[{k}]: y lower bound misses ellipse arc")
        if y_hi_req * box_scale > Y * S:
            fail(f"{label}[{k}]: Y upper bound misses ellipse arc")


def compute_ratio_int(box_s, box_o) -> int:
    # Exact upper bound T_R * |p' - s| * |p' + conj(s)| / |s|^2
    a, b, c, e = box_s
    x, X, y, Y = box_o
    ymin_s = max(0, c, -e)
    s_min = a * a + ymin_s * ymin_s
    if s_min <= 0:
        fail("compute_ratio_int non-positive s_min")
    dy = max(abs(Y - c), abs(y - e))
    h = dy * dy
    dx = max(abs(X - a), abs(b - x))
    rad = (dx * dx + h) * ((X + b) * (X + b) + h)
    root = isqrt_ceil(T_R * T_R * rad)
    return ceil_div(root, s_min)


def compute_band_c5_C(gp_num: int, gc_num: int, den2: int,
                      Xp: int, Xc: int, gyp_num: int, gyc_num: int, den: int,
                      h_num: int, h_den: int, K: int, q_cheb: int):
    # Exact dual attainment check: 2 * h * Xp / den < 1
    if 2 * h_num * Xp >= h_den * den:
        fail("Dual attainment condition 2*h*X_p < 1 violated")
    # rho = exp(4 * pi * (gyp + gyc) * h)
    rho_arg_hi = ceil_div(4 * PI_HI * (gyp_num + gyc_num) * h_num, den * h_den)
    _, rho_hi = exp_pos_pt_iv(rho_arg_hi)
    # theta = 2 * pi * (Xp + Xc) / den * h
    theta_hi = ceil_div(2 * PI_HI * (Xp + Xc) * h_num, den * h_den)
    half_pi_lo = floor_div(PI_LO, 2)
    if theta_hi < half_pi_lo:
        c_iv, _ = cos_sin_pt_iv(theta_hi)
        cc_lo = max(0, c_iv[0])
    else:
        cc_lo = 0
    # vv = 8 * pi^2 * (Xp^2 + Xc^2) / den^2 * h^2
    pi2_hi = ceil_div(PI_HI * PI_HI, S)
    vv_hi = ceil_div(8 * pi2_hi * (Xp * Xp + Xc * Xc) * h_num * h_num, den2 * h_den * h_den)
    rv_hi = ceil_div(rho_hi * vv_hi, S)
    a4_lo = S - ceil_div(rv_hi, 30)
    a5_lo = S - ceil_div(5 * rv_hi, 192)
    if not (a4_lo > 0 or cc_lo > 0):
        fail("Order-4 exponential determinant positivity failed")
    c5_lo = a5_lo if a5_lo > cc_lo else cc_lo
    if c5_lo <= 0:
        fail("Order-5 exponential determinant positivity failed")
    # C_lo = (2*pi)^4 * gp * gc * c5 / (24 * rho * q_cheb * K^4) as exact Fraction lower bound
    # Use (2*PI_LO)^4 / S^4 * (gp_num*gc_num / den2^2) * (c5_lo / S) / (24 * (rho_hi/S) * q_cheb * K^4)
    # Note one S cancels between c5_lo/S and rho_hi/S!
    twopi_lo = 2 * PI_LO
    tp2_lo = floor_div(twopi_lo * twopi_lo, S)
    tp4_lo = floor_div(tp2_lo * tp2_lo, S)  # floor((2*pi)^4 * S)
    C_num = tp4_lo * gp_num * gc_num * c5_lo
    C_den = S * den2 * den2 * 24 * rho_hi * q_cheb * (K ** 4)
    return c5_lo, C_num, C_den


def verify_pair_witness(code: int, p_idx: int, c_idx: int,
                        pbox, cbox, den: int, den2: int,
                        gp_num: int, gyp_num: int, gc_num: int, gyc_num: int,
                        delta_num: int, delta_den: int, eps_den: int,
                        a_trim_q: Fraction, Ma_q: Fraction, q_cheb: int,
                        U_tile_half: list, U_tile_trim: list, V_tile_c: list,
                        tile_ranges: list, Rp_row: list, Rc_row: list,
                        E_half: list, E_trim: list) -> int:
    Xp = pbox[1]
    Xc = cbox[1]
    if code > 0:
        K = code
        if K < 1 or K > 200:
            fail(f"Mode 1 K={K} out of bounds at ({p_idx},{c_idx})")
        c5_lo, C_num, C_den = compute_band_c5_C(
            gp_num, gc_num, den2, Xp, Xc, gyp_num, gyc_num, den,
            1, K, K, q_cheb
        )
        # Capacity check: C_lo * (1/4)^5 > delta
        if C_num * delta_den <= delta_num * 1024 * C_den:
            fail(f"Mode 1 capacity check failed at ({p_idx},{c_idx}) K={K}")
        rhs = T_R3 * delta_den * c5_lo
        lhs_mult = delta_num * eps_den * S
        if rhs <= 0:
            fail(f"Mode 1 non-positive budget at ({p_idx},{c_idx})")
        B_req = (rhs - 1) // lhs_mult
        for m in range(len(tile_ranges)):
            if U_tile_half[m] * V_tile_c[m] <= B_req:
                continue
            lo_o, hi_o = tile_ranges[m]
            for o in range(lo_o, hi_o):
                if Rp_row[o] * E_half[o] * Rc_row[o] > B_req:
                    fail(f"Mode 1 error check failed at ({p_idx},{c_idx}) tile={m} o={o}")
        return 1
    elif code < 0:
        K = -code
        if K < 1 or K > 200:
            fail(f"Mode 2 K={K} out of bounds at ({p_idx},{c_idx})")
        h_q = (2 * a_trim_q) / K
        c5_lo, C_num, C_den = compute_band_c5_C(
            gp_num, gc_num, den2, Xp, Xc, gyp_num, gyc_num, den,
            h_q.numerator, h_q.denominator, K, q_cheb
        )
        # Capacity check on [-a_trim, a_trim]: C_lo * Ma^5 > delta
        Ma5_num = Ma_q.numerator ** 5
        Ma5_den = Ma_q.denominator ** 5
        if C_num * Ma5_num * delta_den <= delta_num * C_den * Ma5_den:
            fail(f"Mode 2 capacity check failed at ({p_idx},{c_idx}) K={K}")
        # Error check with trimmed exponential factor exp(2*pi*a_trim*|Im p'|):
        rhs = T_R3 * delta_den * c5_lo
        lhs_mult = delta_num * eps_den * S
        if rhs <= 0:
            fail(f"Mode 2 non-positive budget at ({p_idx},{c_idx})")
        B_req = (rhs - 1) // lhs_mult
        for m in range(len(tile_ranges)):
            if U_tile_trim[m] * V_tile_c[m] <= B_req:
                continue
            lo_o, hi_o = tile_ranges[m]
            for o in range(lo_o, hi_o):
                if Rp_row[o] * E_trim[o] * Rc_row[o] > B_req:
                    fail(f"Mode 2 error check failed at ({p_idx},{c_idx}) tile={m} o={o}")
        return 2
    else:
        fail(f"Zero pair witness code at ({p_idx},{c_idx})")


def verify_typeE_arc(entry: dict, t1_cx: Fraction, t1_r: Fraction,
                     base_arcs: int, beta_q: Fraction) -> int:
    j = parse_bounded_int(entry.get("j"), 0, base_arcs - 1, "excl.j")
    n_sub = parse_bounded_int(entry.get("n_sub"), 1, 64, "excl.n_sub")
    n_t = parse_bounded_int(entry.get("n_t"), 8, 512, "excl.n_t")
    normals = require_list(entry.get("normals"), "excl.normals")
    thresholds = require_list(entry.get("thresholds"), "excl.thresholds")
    if len(normals) != n_sub or len(thresholds) != n_sub:
        fail(f"Type-E arc j={j}: normals/thresholds length mismatch")

    cx_iv = rat_to_iv(t1_cx)
    r_iv = rat_to_iv(t1_r)
    r2_iv = rat_to_iv(t1_r * t1_r)
    cx2_r2_iv = rat_to_iv(t1_cx * t1_cx + t1_r * t1_r)
    two_cx_r_iv = rat_to_iv(2 * t1_cx * t1_r)
    pi_iv = (PI_LO, PI_HI)
    pi2_hi = ceil_div(PI_HI * PI_HI, S)

    tot_den = base_arcs * n_sub
    dth_hi = ceil_div(2 * PI_HI, tot_den)
    dth2_8_hi = ceil_div(ceil_div(dth_hi * dth_hi, S), 8)
    # Constants for E_th and E_S:
    # C_th = pi^2 * r^2 + pi * r
    c_th_hi = ceil_div(pi2_hi * r2_iv[1], S) + ceil_div(PI_HI * r_iv[1], S)
    # C_S = (pi^2 / 3) * r^2 + (pi / 2) * r
    c_S_hi = ceil_div(pi2_hi * r2_iv[1], 3 * S) + ceil_div(PI_HI * r_iv[1], 2 * S)
    # Precompute endpoints 0..n_sub along arc j
    ep_z = []
    ep_S = []
    ep_cos_th = []
    for k in range(n_sub + 1):
        c_th, s_th = cos_sin_iv(angle_turn_iv(j * n_sub + k, tot_den))
        zx = iv_add(cx_iv, iv_mul(r_iv, c_th))
        zy = iv_mul(r_iv, s_th)
        if zx[0] <= 0:
            fail(f"Type-E arc j={j}: non-positive Re(z)")
        Sx, Sy = eval_sinc_complex_iv(zx, zy)
        ep_z.append((zx, zy))
        ep_S.append((Sx, Sy))
        ep_cos_th.append(c_th)

    # Precompute K(z_k, t_m) = e^{2*pi*y*t} * (cos(2*pi*x*t) - i*sin(2*pi*x*t)) for all n_sub+1 endpoints
    # Using exact midpoint interval t_m = (-n_t + 2*m) / (2 * n_t)
    ep_K = []
    for k in range(n_sub + 1):
        zx, zy = ep_z[k]
        two_pi_x = iv_mul((2 * PI_LO, 2 * PI_HI), zx)
        two_pi_y = iv_mul((2 * PI_LO, 2 * PI_HI), zy)
        k_row = []
        for m in range(n_t + 1):
            t_num = -n_t + 2 * m
            t_den = 2 * n_t
            if t_num >= 0:
                ax = (floor_div(two_pi_x[0] * t_num, t_den), ceil_div(two_pi_x[1] * t_num, t_den))
                ay = (floor_div(two_pi_y[0] * t_num, t_den), ceil_div(two_pi_y[1] * t_num, t_den))
            else:
                ax = (floor_div(two_pi_x[1] * t_num, t_den), ceil_div(two_pi_x[0] * t_num, t_den))
                ay = (floor_div(two_pi_y[1] * t_num, t_den), ceil_div(two_pi_y[0] * t_num, t_den))
            e_iv = exp_iv(ay)
            c_iv, s_iv = cos_sin_iv(ax)
            # Re(K) = e * cos, Im(K) = -e * sin -> for Re(v * K) = vx * (e*cos) + vy * (e*sin)
            ec = iv_mul(e_iv, c_iv)
            es = iv_mul(e_iv, s_iv)
            k_row.append((ec, es))
        ep_K.append(k_row)

    beta_num = beta_q.numerator
    beta_den = beta_q.denominator

    for s_idx in range(n_sub):
        nv = require_list(normals[s_idx], f"excl[{j}].normals[{s_idx}]")
        if len(nv) != 2:
            fail(f"Type-E arc j={j} sub={s_idx}: normal must have length 2")
        vx = parse_bounded_int(nv[0], -10000000, 10000000, "vx")
        vy = parse_bounded_int(nv[1], -10000000, 10000000, "vy")
        v2 = vx * vx + vy * vy
        if v2 <= 0:
            fail(f"Type-E arc j={j} sub={s_idx}: zero normal")
        vnorm_hi = isqrt_ceil(v2 * S * S)
        l_int = parse_bounded_int(thresholds[s_idx], -1000000000, 1000000000, "threshold")
        L_scaled = l_int * S

        zx0, zy0 = ep_z[s_idx]
        zx1, zy1 = ep_z[s_idx + 1]
        # Exact quadrant-monotone Y_max and Z_max^2 = cx^2 + r^2 + 2*cx*r*max(cos th0, cos th1)
        Y_max_hi = max(abs(zy0[0]), abs(zy0[1]), abs(zy1[0]), abs(zy1[1]))
        cos_max_hi = max(ep_cos_th[s_idx][1], ep_cos_th[s_idx + 1][1])
        two_cx_r_fac = two_cx_r_iv[1] if cos_max_hi >= 0 else two_cx_r_iv[0]
        Z2_max_hi = cx2_r2_iv[1] + ceil_div(two_cx_r_fac * cos_max_hi, S)
        if Z2_max_hi <= 0:
            fail(f"Type-E arc j={j} sub={s_idx}: non-positive Z2_max")
        _, e_py_hi = exp_pos_pt_iv(ceil_div(PI_HI * Y_max_hi, S))

        # Exact chord error bounds (scaled by S)
        E_th_hi = ceil_div(ceil_div(dth2_8_hi * c_th_hi, S) * e_py_hi, S)
        E_S_hi = ceil_div(ceil_div(dth2_8_hi * c_S_hi, S) * e_py_hi, S)
        # E_t = (1 / (8 * n_t^2)) * (4 * pi^2 * Z2_max) * e^{pi * Y_max}
        #     = (pi^2 * Z2_max * e_py) / (2 * n_t^2)
        E_t_hi = ceil_div(ceil_div(pi2_hi * Z2_max_hi, S) * e_py_hi, 2 * n_t * n_t * S)

        v_E_t_hi = ceil_div(vnorm_hi * E_t_hi, S)
        v_E_S_hi = ceil_div(vnorm_hi * E_S_hi, S)
        v_E_th_hi = ceil_div(vnorm_hi * E_th_hi, S)
        ang_err_hi = ceil_div(beta_num * v_E_th_hi, beta_den) + v_E_S_hi

        # Check both endpoints r in {0, 1}
        for r in (0, 1):
            Sx, Sy = ep_S[s_idx + r]
            # Re(v * S) = vx * Sx - vy * Sy (need strict lower bound)
            t1 = iv_mul_int(Sx, vx)
            t2 = iv_mul_int(Sy, vy)
            R_lo = t1[0] - t2[1]
            # Require Re(v * S(z(theta))) > 0 for ALL theta on sub-arc (needed for sigma >= 1)
            if R_lo - v_E_S_hi <= 0:
                fail(f"Type-E arc j={j} sub={s_idx} end={r}: Re(v*S) not strictly positive on arc")
            k_row = ep_K[s_idx + r]
            w_hi = []
            for m in range(n_t + 1):
                ec, es = k_row[m]
                # Re(v * K) = vx * ec + vy * es (need strict upper bound + |v|*E_t)
                p1 = iv_mul_int(ec, vx)
                p2 = iv_mul_int(es, vy)
                w_hi.append(p1[1] + p2[1] + v_E_t_hi)
            # Exact piecewise-linear bathtub integral upper bound
            sum_integ_hi = 0
            for m in range(n_t):
                a_v = w_hi[m]
                b_v = w_hi[m + 1]
                lo_v = a_v if a_v < b_v else b_v
                hi_v = b_v if a_v < b_v else a_v
                if hi_v <= L_scaled:
                    continue
                elif lo_v >= L_scaled:
                    sum_integ_hi += ceil_div(a_v + b_v - 2 * L_scaled, 2 * n_t)
                else:
                    h_pos = hi_v - L_scaled
                    span = hi_v - lo_v
                    sum_integ_hi += ceil_div(h_pos * h_pos, 2 * n_t * span)
            B_hi = ceil_div(beta_num * L_scaled, beta_den) + 2 * sum_integ_hi
            if B_hi - R_lo + ang_err_hi >= 0:
                fail(f"Type-E bathtub check failed at j={j} sub={s_idx} end={r}")
    return n_sub


def verify_cert_obj(root, check_typeE: bool = True, check_pairs: bool = True) -> dict:
    root = require_dict(root, "root")
    if require_str(root.get("schema_version"), "schema_version") != "c1d_lb_cert_v1":
        fail("Invalid schema_version")
    if require_str(root.get("constant_id"), "constant_id") != "1d":
        fail("Invalid constant_id")
    if require_str(root.get("bound_type"), "bound_type") != "lower":
        fail("Invalid bound_type")
    if require_bool(root.get("unconditional"), "unconditional") is not False:
        fail("C_1d transfer certificate MUST set unconditional=false")
    if not require_str(root.get("conditional_dependency"), "conditional_dependency"):
        fail("conditional_dependency must be non-empty")

    # 1. Verify hardcoded canonical SHA-256 pin on tomar_upstream
    tu = require_dict(root.get("tomar_upstream"), "tomar_upstream")
    tu_sha_claimed = require_str(root.get("tomar_upstream_sha256"), "tomar_upstream_sha256")
    tu_sha_actual = hashlib.sha256(canonical_json_str(tu).encode("utf-8")).hexdigest()
    if tu_sha_actual != tu_sha_claimed or tu_sha_actual != PINNED_TOMAR_UPSTREAM_SHA256:
        fail("tomar_upstream SHA-256 pin mismatch")
    if require_str(tu.get("variant"), "tu.variant") != "Cp":
        fail("tomar_upstream.variant must be Cp")
    if require_str(tu.get("part_000_sha256"), "tu.part_000_sha256") != PINNED_PART_000_SHA256:
        fail("tomar_upstream.part_000_sha256 mismatch")
    if require_str(tu.get("tomar_header_lf_sha256"), "tu.header_sha") != PINNED_HEADER_LF_SHA256:
        fail("tomar_upstream.tomar_header_lf_sha256 mismatch")

    tau_q = parse_rat(tu.get("tau"), "tu.tau")
    iv_eps_q = parse_rat(tu.get("iv_eps"), "tu.iv_eps")
    sota_tu_q = parse_rat(tu.get("kir2026b_sota_lb"), "tu.kir2026b_sota_lb")
    if tau_q != Fraction(1, 4):
        fail("tomar_upstream.tau must be 1/4")
    if iv_eps_q != Fraction(1, 1000000):
        fail("tomar_upstream.iv_eps must be 1/1000000")
    if sota_tu_q != PINNED_KIR2026B_SOTA:
        fail("tomar_upstream.kir2026b_sota_lb mismatch")

    t1_raw = require_list(tu.get("T1"), "tu.T1")
    if len(t1_raw) != 3:
        fail("tu.T1 must have 3 entries")
    t1_cx = parse_rat(t1_raw[0], "T1.cx")
    t1_rx = parse_rat(t1_raw[1], "T1.rx")
    t1_ry = parse_rat(t1_raw[2], "T1.ry")
    if t1_rx != t1_ry or t1_rx <= 0 or t1_cx <= t1_rx:
        fail("T1 must be a positive-real-part circle")

    tiles_raw = require_list(tu.get("tiles"), "tu.tiles")
    if len(tiles_raw) != 25:
        fail("tomar_upstream.tiles must have 25 auxiliary ellipses")
    tiles = []
    for ti, row in enumerate(tiles_raw):
        r = require_list(row, f"tiles[{ti}]")
        if len(r) != 4:
            fail(f"tiles[{ti}] must have 4 parameters")
        tiles.append((
            parse_rat(r[0], f"tiles[{ti}].cx"),
            parse_rat(r[1], f"tiles[{ti}].cy"),
            parse_rat(r[2], f"tiles[{ti}].rx"),
            parse_rat(r[3], f"tiles[{ti}].ry"),
        ))

    # 2. Parameters & mathematical preconditions
    params = require_dict(root.get("parameters"), "parameters")
    claimed_lb = parse_rat(params.get("claimed_lb"), "params.claimed_lb")
    sota_lb = parse_rat(params.get("sota_lb"), "params.sota_lb")
    if sota_lb != PINNED_KIR2026B_SOTA:
        fail("parameters.sota_lb must match pinned [Kir2026b] SOTA")
    if claimed_lb <= sota_lb:
        fail("claimed_lb does not strictly improve [Kir2026b] SOTA")
    if not (Fraction(4, 3) < claimed_lb < Fraction(3, 2)):
        fail("claimed_lb outside valid transfer regime (4/3, 3/2)")

    box_scale = parse_bounded_int(params.get("box_scale"), 1000, 100000000, "params.box_scale")
    base_arcs = parse_bounded_int(params.get("base_primary_arcs"), 4, 4096, "params.base_primary_arcs")
    if (base_arcs % 4) != 0:
        fail("base_primary_arcs must be divisible by 4")
    a_trim_q = parse_rat(params.get("a_trim"), "params.a_trim")
    _norm_scale = parse_bounded_int(params.get("normal_scale"), 1, 10000000, "params.normal_scale")
    q_cheb = parse_bounded_int(params.get("quartic_chebyshev_denom"), 1, 1000000, "params.q_cheb")
    if q_cheb != 5120:
        fail("quartic_chebyshev_denom must equal certified constant-sign value 5120")

    beta_q = Fraction(1, 1) - Fraction(1, 1) / claimed_lb
    delta_q = beta_q - tau_q
    if delta_q <= 0:
        fail("delta must be strictly positive")
    if not (Fraction(7, 16) < a_trim_q < Fraction(1, 2)):
        fail("Invalid symmetric interior trim parameter a_trim")
    Ma_q = tau_q - 2 * (1 - 2 * a_trim_q)
    if Ma_q <= 0:
        fail("Non-positive trimmed interior mass bound M_a")

    # 3. Parse & validate complete partition of T1 primary circle (excluded U active)
    excl_raw = require_list(root.get("excluded_primary_arcs"), "excluded_primary_arcs")
    act_raw = require_list(root.get("active_primary_arcs"), "active_primary_arcs")
    covered = [0] * base_arcs

    excl_entries = []
    for entry in excl_raw:
        e = require_dict(entry, "excl_entry")
        j = parse_bounded_int(e.get("j"), 0, base_arcs - 1, "excl.j")
        if covered[j] != 0:
            fail(f"Duplicate coverage on primary arc j={j}")
        covered[j] = 1
        excl_entries.append(e)

    # Group active primary arcs by j and verify contiguous sub=0..n_sub-1 + exact box containment
    active_by_j = {}
    active_pri_boxes = []
    cx_iv = rat_to_iv(t1_cx)
    r_iv = rat_to_iv(t1_rx)
    for idx, entry in enumerate(act_raw):
        e = require_dict(entry, f"active[{idx}]")
        j = parse_bounded_int(e.get("j"), 0, base_arcs - 1, "active.j")
        n_sub = parse_bounded_int(e.get("n_sub"), 1, 64, "active.n_sub")
        sub = parse_bounded_int(e.get("sub"), 0, n_sub - 1, "active.sub")
        b_raw = require_list(e.get("box"), f"active[{idx}].box")
        if len(b_raw) != 4:
            fail(f"active[{idx}].box must have length 4")
        box = [parse_bounded_int(v, -1000000000, 1000000000, f"active[{idx}].box") for v in b_raw]
        x, X, y, Y = box
        if x <= 0 or x > X or y > Y:
            fail(f"active[{idx}].box invalid coordinates")
        # Exact cos/sin containment of sub-arc [j*n_sub+sub, j*n_sub+sub+1] / (base_arcs*n_sub)
        tot_den = base_arcs * n_sub
        c0, s0 = cos_sin_iv(angle_turn_iv(j * n_sub + sub, tot_den))
        c1, s1 = cos_sin_iv(angle_turn_iv(j * n_sub + sub + 1, tot_den))
        x0_iv = iv_add(cx_iv, iv_mul(r_iv, c0))
        x1_iv = iv_add(cx_iv, iv_mul(r_iv, c1))
        y0_iv = iv_mul(r_iv, s0)
        y1_iv = iv_mul(r_iv, s1)
        if x * S > min(x0_iv[0], x1_iv[0]) * box_scale:
            fail(f"active[{idx}]: x misses T1 sub-arc")
        if max(x0_iv[1], x1_iv[1]) * box_scale > X * S:
            fail(f"active[{idx}]: X misses T1 sub-arc")
        if y * S > min(y0_iv[0], y1_iv[0]) * box_scale:
            fail(f"active[{idx}]: y misses T1 sub-arc")
        if max(y0_iv[1], y1_iv[1]) * box_scale > Y * S:
            fail(f"active[{idx}]: Y misses T1 sub-arc")
        if j not in active_by_j:
            active_by_j[j] = (n_sub, set())
        if active_by_j[j][0] != n_sub:
            fail(f"Inconsistent n_sub on active arc j={j}")
        if sub in active_by_j[j][1]:
            fail(f"Duplicate active sub-arc j={j} sub={sub}")
        active_by_j[j][1].add(sub)
        active_pri_boxes.append(box)

    for j, (n_sub, subs) in active_by_j.items():
        if len(subs) != n_sub:
            fail(f"Incomplete active sub-arcs on j={j}")
        if covered[j] != 0:
            fail(f"Overlap between excluded and active on j={j}")
        covered[j] = 2

    for j in range(base_arcs):
        if covered[j] == 0:
            fail(f"Missing coverage of primary arc j={j}")

    # 4. Parse & verify exact ellipse coverage of all 25 Tomar auxiliary tiles (current & older)
    cur_by_tile_raw = require_list(root.get("current_boxes_by_tile"), "current_boxes_by_tile")
    old_by_tile_raw = require_list(root.get("older_boxes_by_tile"), "older_boxes_by_tile")
    if len(cur_by_tile_raw) != len(tiles) or len(old_by_tile_raw) != len(tiles):
        fail("Auxiliary tile count mismatch")

    cur_boxes = []
    for ti in range(len(tiles)):
        tlist = require_list(cur_by_tile_raw[ti], f"cur_tile[{ti}]")
        parsed = []
        for k, braw in enumerate(tlist):
            bl = require_list(braw, f"cur[{ti}][{k}]")
            if len(bl) != 4:
                fail(f"cur[{ti}][{k}] must have 4 coords")
            parsed.append([parse_bounded_int(v, -1000000000, 1000000000, "cur_coord") for v in bl])
        cx_q, cy_q, rx_q, ry_q = tiles[ti]
        check_ellipse_coverage(cx_q, cy_q, rx_q, ry_q, parsed, box_scale, f"cur_tile[{ti}]")
        cur_boxes.extend(parsed)

    old_boxes = []
    tile_ranges = []
    for ti in range(len(tiles)):
        tlist = require_list(old_by_tile_raw[ti], f"old_tile[{ti}]")
        parsed = []
        for k, braw in enumerate(tlist):
            bl = require_list(braw, f"old[{ti}][{k}]")
            if len(bl) != 4:
                fail(f"old[{ti}][{k}] must have 4 coords")
            parsed.append([parse_bounded_int(v, -1000000000, 1000000000, "old_coord") for v in bl])
        cx_q, cy_q, rx_q, ry_q = tiles[ti]
        check_ellipse_coverage(cx_q, cy_q, rx_q, ry_q, parsed, box_scale, f"old_tile[{ti}]")
        start_o = len(old_boxes)
        old_boxes.extend(parsed)
        tile_ranges.append((start_o, len(old_boxes)))

    # Strict real-part separation between primary and current boxes (no negative sentinels)
    has_max_pri = False
    max_pri_X = 0
    for b in active_pri_boxes:
        if not has_max_pri or b[1] > max_pri_X:
            max_pri_X = b[1]
            has_max_pri = True
    has_min_cur = False
    min_cur_x = 0
    for b in cur_boxes:
        if not has_min_cur or b[0] < min_cur_x:
            min_cur_x = b[0]
            has_min_cur = True
    if not (has_max_pri and has_min_cur) or max_pri_X >= min_cur_x:
        fail("Active primary and current frequency boxes are not strictly real-part disjoint")

    # 5. Structural validation of pair_witness_codes (fast upfront check)
    pw_raw = require_list(root.get("pair_witness_codes"), "pair_witness_codes")
    if len(pw_raw) != len(active_pri_boxes):
        fail("pair_witness_codes row count mismatch")
    pair_codes = []
    n_m1 = 0
    n_m2 = 0
    for p_idx, row_raw in enumerate(pw_raw):
        row = require_list(row_raw, f"pw[{p_idx}]")
        if len(row) != len(cur_boxes):
            fail(f"pw[{p_idx}] column count mismatch")
        prow = []
        for c_idx, v in enumerate(row):
            code = parse_bounded_int(v, -200, 200, f"pw[{p_idx}][{c_idx}]")
            if code > 0:
                n_m1 += 1
            elif code < 0:
                n_m2 += 1
            else:
                fail(f"Zero witness code at ({p_idx},{c_idx})")
            prow.append(code)
        pair_codes.append(prow)

    # Check derived_witness consistency
    dw = require_dict(root.get("derived_witness"), "derived_witness")
    if parse_rat(dw.get("delta_exact"), "dw.delta_exact") != delta_q:
        fail("derived_witness.delta_exact mismatch")
    if parse_rat(dw.get("strict_improvement_vs_sota"), "dw.gain") != claimed_lb - sota_lb:
        fail("derived_witness.strict_improvement_vs_sota mismatch")
    if parse_rat(dw.get("trimmed_mass_lb"), "dw.trimmed_mass_lb") != Ma_q:
        fail("derived_witness.trimmed_mass_lb mismatch")
    if parse_bounded_int(dw.get("excluded_primary_count"), 0, 4096, "dw.excl") != len(excl_entries):
        fail("derived_witness.excluded_primary_count mismatch")
    if parse_bounded_int(dw.get("active_primary_count"), 1, 16384, "dw.act") != len(active_pri_boxes):
        fail("derived_witness.active_primary_count mismatch")
    if parse_bounded_int(dw.get("current_box_count"), 1, 65536, "dw.cur") != len(cur_boxes):
        fail("derived_witness.current_box_count mismatch")
    if parse_bounded_int(dw.get("older_box_count"), 1, 65536, "dw.old") != len(old_boxes):
        fail("derived_witness.older_box_count mismatch")
    if parse_bounded_int(dw.get("mode1_pair_count"), 0, 10000000, "dw.m1") != n_m1:
        fail("derived_witness.mode1_pair_count mismatch")
    if parse_bounded_int(dw.get("mode2_pair_count"), 0, 10000000, "dw.m2") != n_m2:
        fail("derived_witness.mode2_pair_count mismatch")

    # 6. Full exact Type-E bathtub proof on all excluded primary arcs
    total_typeE_subarcs = 0
    if check_typeE:
        for e in excl_entries:
            total_typeE_subarcs += verify_typeE_arc(e, t1_cx, t1_rx, base_arcs, beta_q)

    # 7. Full exact 2-level hierarchical active-pair certification across all 155,520 pairs
    pair_cache = None
    if check_pairs:
        den = box_scale
        den2 = den * den
        eps_den = iv_eps_q.denominator
        delta_num = delta_q.numerator
        delta_den = delta_q.denominator

        # Precompute E_half and E_trim upper bounds (scaled by T_R) for all older boxes
        E_half = []
        E_trim = []
        for obox in old_boxes:
            oy_max_num = max(-obox[2], obox[3])
            _, eh = exp_pos_pt_iv(ceil_div(PI_HI * oy_max_num, den))
            _, et = exp_pos_pt_iv(ceil_div(2 * PI_HI * a_trim_q.numerator * oy_max_num, a_trim_q.denominator * den))
            E_half.append(ceil_div(eh * T_R, S))
            E_trim.append(ceil_div(et * T_R, S))

        # Precompute R_cur[c][o] and per-tile max V_tile[c][m]
        R_cur = []
        V_tile = []
        gc_nums = []
        gyc_nums = []
        for cbox in cur_boxes:
            a, b, c, e = cbox
            ymin = max(0, c, -e)
            gc_nums.append(a * a + ymin * ymin)
            gyc_nums.append(max(-c, e))
            row = [compute_ratio_int(cbox, obox) for obox in old_boxes]
            R_cur.append(row)
            vt = []
            for lo_o, hi_o in tile_ranges:
                has_v = False
                mv = 0
                for o in range(lo_o, hi_o):
                    if not has_v or row[o] > mv:
                        mv = row[o]
                        has_v = True
                vt.append(mv)
            V_tile.append(vt)

        # Verify every active primary box against every current box
        for p_idx, pbox in enumerate(active_pri_boxes):
            a, b, c, e = pbox
            ymin = max(0, c, -e)
            gp_num = a * a + ymin * ymin
            gyp_num = max(-c, e)
            Rp_row = [compute_ratio_int(pbox, obox) for obox in old_boxes]
            U_tile_half = []
            U_tile_trim = []
            for lo_o, hi_o in tile_ranges:
                has_u = False
                mu_h = 0
                mu_t = 0
                for o in range(lo_o, hi_o):
                    uh = Rp_row[o] * E_half[o]
                    ut = Rp_row[o] * E_trim[o]
                    if not has_u:
                        mu_h = uh
                        mu_t = ut
                        has_u = True
                    else:
                        if uh > mu_h:
                            mu_h = uh
                        if ut > mu_t:
                            mu_t = ut
                U_tile_half.append(mu_h)
                U_tile_trim.append(mu_t)
            prow = pair_codes[p_idx]
            for c_idx in range(len(cur_boxes)):
                verify_pair_witness(
                    prow[c_idx], p_idx, c_idx,
                    pbox, cur_boxes[c_idx], den, den2,
                    gp_num, gyp_num, gc_nums[c_idx], gyc_nums[c_idx],
                    delta_num, delta_den, eps_den,
                    a_trim_q, Ma_q, q_cheb,
                    U_tile_half, U_tile_trim, V_tile[c_idx], tile_ranges,
                    Rp_row, R_cur[c_idx], E_half, E_trim
                )
            if p_idx == 0:
                pair_cache = (
                    pbox, cur_boxes[0], den, den2,
                    gp_num, gyp_num, gc_nums[0], gyc_nums[0],
                    eps_den, a_trim_q, Ma_q, q_cheb,
                    U_tile_half, U_tile_trim, V_tile[0], tile_ranges,
                    Rp_row, R_cur[0], E_half, E_trim, prow[0]
                )

    return {
        "tu_sha": tu_sha_actual,
        "claimed_lb": claimed_lb,
        "sota_lb": sota_lb,
        "gain": claimed_lb - sota_lb,
        "delta_q": delta_q,
        "excl_count": len(excl_entries),
        "typeE_subarcs": total_typeE_subarcs,
        "act_count": len(active_pri_boxes),
        "cur_count": len(cur_boxes),
        "old_count": len(old_boxes),
        "n_m1": n_m1,
        "n_m2": n_m2,
        "pair_cache": pair_cache,
    }


def expect_reject(name: str, fn) -> None:
    try:
        fn()
    except VerificationError:
        return
    fail(f"Negative control {name} FAILED TO REJECT")


def run_negative_controls(base_cert: dict, pair_cache) -> int:
    # NC-01..NC-08: Strict JSON parser & ASCII digit exploits
    expect_reject("NC-01_float_literal", lambda: strict_json_loads('{"x": 1.333333333465}'))
    expect_reject("NC-02_sci_notation", lambda: strict_json_loads('{"x": 1E-6}'))
    expect_reject("NC-03_nan_token", lambda: strict_json_loads('{"x": NaN}'))
    expect_reject("NC-04_nested_dup_key", lambda: strict_json_loads('{"a": {"k": 1, "k": 2}}'))
    expect_reject("NC-05_invalid_unicode", lambda: strict_json_loads('{"s": "\\uZZZZ"}'))
    expect_reject("NC-06_lone_surrogate", lambda: strict_json_loads('{"s": "\\uD800"}'))
    expect_reject("NC-07_non_ascii_digit", lambda: parse_rat("\u0661/2", "nc07"))
    expect_reject("NC-08_superscript_digit", lambda: parse_rat("\u00b2/3", "nc08"))

    # NC-09: Claim unconditional=true
    c = copy.deepcopy(base_cert)
    c["unconditional"] = True
    expect_reject("NC-09_unconditional_true", lambda: verify_cert_obj(c, False, False))

    # NC-10: Forge Tomar upstream tau (SHA-256 pin mismatch)
    c = copy.deepcopy(base_cert)
    c["tomar_upstream"]["tau"] = "1/5"
    expect_reject("NC-10_forged_tomar_pin", lambda: verify_cert_obj(c, False, False))

    # NC-11: Forge quartic Chebyshev denominator (5120 -> 2560)
    c = copy.deepcopy(base_cert)
    c["parameters"]["quartic_chebyshev_denom"] = 2560
    expect_reject("NC-11_forged_quartic_denom", lambda: verify_cert_obj(c, False, False))

    # NC-12: Claimed LB fails to beat [Kir2026b] SOTA
    c = copy.deepcopy(base_cert)
    c["parameters"]["claimed_lb"] = "1000000000081/750000000000"
    expect_reject("NC-12_no_sota_gain", lambda: verify_cert_obj(c, False, False))

    # NC-13: Missing primary arc breaking full-turn coverage
    c = copy.deepcopy(base_cert)
    c["excluded_primary_arcs"].pop(0)
    expect_reject("NC-13_missing_primary_arc", lambda: verify_cert_obj(c, False, False))

    # NC-14: Shrunk auxiliary ellipse box breaking cos/sin interval containment
    c = copy.deepcopy(base_cert)
    c["current_boxes_by_tile"][0][0][1] -= 100
    expect_reject("NC-14_shrunk_ellipse_box", lambda: verify_cert_obj(c, False, False))

    # NC-15: Real Type-E bathtub rejection on negated normal
    c = copy.deepcopy(base_cert)
    c["excluded_primary_arcs"][0]["normals"][0][0] = -c["excluded_primary_arcs"][0]["normals"][0][0]
    c["excluded_primary_arcs"][0]["normals"][0][1] = -c["excluded_primary_arcs"][0]["normals"][0][1]
    expect_reject("NC-15_forged_typeE_normal", lambda: verify_cert_obj(c, True, False))

    # NC-16: Invalid zero pair witness code
    c = copy.deepcopy(base_cert)
    c["pair_witness_codes"][0][0] = 0
    expect_reject("NC-16_forged_zero_pair_code", lambda: verify_cert_obj(c, False, False))

    # NC-17: Real active-pair capacity/error rejection on inflated delta (M = 4/3 + 1e-6)
    (
        pbox, cbox, den, den2,
        gp_num, gyp_num, gc_num, gyc_num,
        eps_den, a_trim_q, Ma_q, q_cheb,
        U_tile_half, U_tile_trim, V_tile_c, tile_ranges,
        Rp_row, Rc_row, E_half, E_trim, code0
    ) = pair_cache
    inflated_M = Fraction(4, 3) + Fraction(1, 1000000)
    inflated_delta = (Fraction(1, 1) - Fraction(1, 1) / inflated_M) - Fraction(1, 4)
    expect_reject(
        "NC-17_inflated_delta_pair_fail",
        lambda: verify_pair_witness(
            code0, 0, 0, pbox, cbox, den, den2,
            gp_num, gyp_num, gc_num, gyc_num,
            inflated_delta.numerator, inflated_delta.denominator, eps_den,
            a_trim_q, Ma_q, q_cheb,
            U_tile_half, U_tile_trim, V_tile_c, tile_ranges, Rp_row, Rc_row, E_half, E_trim
        ),
    )

    # NC-18: Huge integer narrowing attack (10^40)
    c = copy.deepcopy(base_cert)
    c["parameters"]["box_scale"] = 10 ** 40
    expect_reject("NC-18_huge_int_bounds", lambda: verify_cert_obj(c, False, False))

    return 18


def main() -> int:
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else (Path(__file__).resolve().parent / "c1d_lb_cert.json")
    try:
        raw_bytes = cert_path.read_bytes()
        cert_sha = hashlib.sha256(raw_bytes).hexdigest()
        cert = strict_json_loads(raw_bytes.decode("utf-8"))
        res = verify_cert_obj(cert, check_typeE=True, check_pairs=True)
        nc_passed = run_negative_controls(cert, res["pair_cache"])
    except (VerificationError, UnicodeDecodeError, OSError) as exc:
        print(f"REJECTED: {exc}")
        return 1

    print("C_1d LB INDEPENDENT VERIFICATION")
    print(f"CERT_SHA256: {cert_sha}")
    print(f"TOMAR_PIN_SHA256: {res['tu_sha']}")
    print("UNCONDITIONAL: false")
    print(f"TYPEE_EXCLUDED_ARCS: {res['excl_count']} (subarcs={res['typeE_subarcs']})")
    print(f"ACTIVE_PAIRS: {res['act_count']}x{res['cur_count']}={res['act_count'] * res['cur_count']} (mode1={res['n_m1']} mode2={res['n_m2']} old={res['old_count']})")
    print(f"CLAIMED_LB_EXACT: {res['claimed_lb'].numerator}/{res['claimed_lb'].denominator}")
    print(f"CLAIMED_LB_DEC20: {format_decimal_trunc(res['claimed_lb'], 20)}")
    print(f"SOTA_LB_EXACT: {res['sota_lb'].numerator}/{res['sota_lb'].denominator}")
    print(f"STRICT_GAIN_EXACT: {res['gain'].numerator}/{res['gain'].denominator}")
    print(f"DELTA_EXACT: {res['delta_q'].numerator}/{res['delta_q'].denominator}")
    print(f"NEGATIVE_CONTROLS: {nc_passed}/{nc_passed} REJECTED")
    print("VERDICT: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
