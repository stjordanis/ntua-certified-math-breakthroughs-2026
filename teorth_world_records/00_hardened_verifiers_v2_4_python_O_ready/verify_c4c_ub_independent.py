#!/usr/bin/env python3
"""Independent zero-float verifier (Engine 1: pure Python 3 stdlib) for WR #80 (C_4c UB).

Certifies C_4c <= 250533219486/100000000000 = 2.50533219486 < 2.505332195455 (PR #1106) < 2.505332197002 (PR #1055) < 2.505332199 ([Don2026-4c3], main),
100% UNCONDITIONAL self-contained exact rational continuum fixed-point certificate at n = 147,456:
  1. Quadratic continuum S-proxy P_S(s) = alpha0 + alpha1*s + alpha2*s^2 with exact cubic chord sag M_d2/(8(|g|n)^2),
  2. Tighter Lipschitz bound Lip((R_B*W)') < 3 and decoupled marked jump 0 <= Delta_H <= 33/10^6,
  3. Exact sigma-asymmetric concavity Phi''(t) < 0, quadratic slope envelope 0 <= W'(s) <= b0+b1*s+b2*s^2,
  4. Exact signed linear-density chi bounds, x_* jump elimination, x_dagger jump <= 1/10^6, H' <= 1/64,
  5. Exact Boole integration on degree <= 3 chi subintervals for all 19 mark knots G_hat(t_k) >= lam*H(t_k),
  6. Exact streaming fixed-point check R_B^* W >= aux * W on all 135,829 ordinary grid nodes,
  7. Exact 24-term atanh conversion certifying 8*log_2(1/lam) < claimed_ub^2.

Zero floats, zero external packages, zero assert statements.
"""
from fractions import Fraction
import hashlib
from math import lcm
from pathlib import Path
import sys

MAX_JSON_DEPTH = 64
MAX_INT_DIGITS = 2000
MAX_RAT_LEN = 4096

PINNED_SOTA_SHA256 = "304ca871cdab1981ab51f02b9678b510cf9cc763b142d6cff361a83bc1195270"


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


def floor_q(x: Fraction) -> int:
    return x.numerator // x.denominator


def ceil_q(x: Fraction) -> int:
    return -((-x.numerator) // x.denominator)


def atanh_ln_bounds(x: Fraction, terms: int = 24):
    if x <= 1:
        fail("atanh_ln_bounds requires x > 1")
    y = (x - 1) / (x + 1)
    y2 = y * y
    s_acc = Fraction(0)
    yp = y
    for k in range(terms):
        s_acc += yp / (2 * k + 1)
        yp *= y2
    return 2 * s_acc, 2 * (s_acc + yp / ((2 * terms + 1) * (1 - y2)))


# ---------------------------------------------------------------------------
# Core WR #80 (C_4c UB) Continuum Fixed-Point Verification
# ---------------------------------------------------------------------------
def verify_cert_obj(cert):
    if not isinstance(cert, dict):
        fail("Top-level certificate must be a JSON object")
    if parse_bounded_int(get_req(cert, "schema_version", "cert"), 1, 1, "schema_version") != 1:
        fail("schema_version must be 1")
    if parse_bounded_int(get_req(cert, "wr_number", "cert"), 80, 80, "wr_number") != 80:
        fail("wr_number must be 80")
    if get_req(cert, "constant_id", "cert") != "4c":
        fail("constant_id must be '4c'")
    if get_req(cert, "side", "cert") != "upper_bound":
        fail("side must be 'upper_bound'")
    uncond = get_req(cert, "unconditional", "cert")
    if not isinstance(uncond, bool) or uncond is not True:
        fail("unconditional must be true for C_4c self-contained continuum certificate")

    sref = get_req(cert, "sota_reference", "cert")
    if not isinstance(sref, dict):
        fail("sota_reference must be an object")
    sref_sha = hashlib.sha256(canonical_json_str(sref).encode("utf-8")).hexdigest()
    if get_req(cert, "sota_reference_sha256", "cert") != PINNED_SOTA_SHA256 or sref_sha != PINNED_SOTA_SHA256:
        fail("sota_reference SHA-256 mismatch")

    p = get_req(cert, "parameters", "cert")
    n = parse_bounded_int(get_req(p, "n", "p"), 3000, 1000000, "p.n")
    j0 = parse_bounded_int(get_req(p, "j0", "p"), 1, n - 1, "p.j0")
    j1 = parse_bounded_int(get_req(p, "j1", "p"), 1, n - 1, "p.j1")
    pieces = parse_bounded_int(get_req(p, "pieces", "p"), 4, 256, "p.pieces")
    step = parse_bounded_int(get_req(p, "step", "p"), 1, 1000, "p.step")
    unit = parse_bounded_int(get_req(p, "unit", "p"), 1, 10**22, "p.unit")
    if unit % step != 0:
        fail("unit not divisible by step")

    kappa = parse_rat(get_req(p, "kappa", "p"), "kappa")
    d0 = parse_rat(get_req(p, "d0", "p"), "d0")
    c0_m = parse_rat(get_req(p, "c0_m", "p"), "c0_m")
    lam = parse_rat(get_req(p, "lam", "p"), "lam")
    aux = parse_rat(get_req(p, "aux", "p"), "aux")
    b0_sl = parse_rat(get_req(p, "b0_sl", "p"), "b0_sl")
    b1_sl = parse_rat(get_req(p, "b1_sl", "p"), "b1_sl")
    b2_sl = parse_rat(get_req(p, "b2_sl", "p"), "b2_sl")
    alpha0 = parse_rat(get_req(p, "alpha0", "p"), "alpha0")
    alpha1 = parse_rat(get_req(p, "alpha1", "p"), "alpha1")
    alpha2 = parse_rat(get_req(p, "alpha2", "p"), "alpha2")
    eps_pos = parse_rat(get_req(p, "eps_pos", "p"), "eps_pos")
    eps_neg = parse_rat(get_req(p, "eps_neg", "p"), "eps_neg")
    c0p = parse_rat(get_req(p, "c_chi0_p", "p"), "c_chi0_p")
    c1p = parse_rat(get_req(p, "c_chi1_p", "p"), "c_chi1_p")
    c0m = parse_rat(get_req(p, "c_chi0_m", "p"), "c_chi0_m")
    c1m = parse_rat(get_req(p, "c_chi1_m", "p"), "c_chi1_m")
    delta_H_max = parse_rat(get_req(p, "delta_H_max", "p"), "delta_H_max")
    claimed_ub = parse_rat(get_req(p, "claimed_ub", "p"), "claimed_ub")
    sota_main = parse_rat(get_req(p, "sota_main_ub", "p"), "sota_main_ub")
    sota_pr1055 = parse_rat(get_req(p, "sota_pr1055_ub", "p"), "sota_pr1055_ub")
    sota_pr1106 = parse_rat(get_req(p, "sota_pr1106_ub", "p"), "sota_pr1106_ub")

    if sota_main != parse_rat(get_req(sref, "live_main_sota_ub", "sref"), "sref.main"):
        fail("sota_main_ub mismatch")
    if sota_pr1055 != parse_rat(get_req(sref, "live_pr1055_sota_ub", "sref"), "sref.pr1055"):
        fail("sota_pr1055_ub mismatch")
    if sota_pr1106 != parse_rat(get_req(sref, "live_pr1106_sota_ub", "sref"), "sref.pr1106"):
        fail("sota_pr1106_ub mismatch")
    if lam <= 0 or lam >= 1 or aux <= lam:
        fail("lam/aux ordering invalid")
    if claimed_ub >= sota_main or claimed_ub >= sota_pr1055 or claimed_ub >= sota_pr1106:
        fail("claimed_ub does not strictly beat live main, PR #1055, and PR #1106")

    # Exact 24-term atanh log2 check early
    _, ln_inv_hi = atanh_ln_bounds(Fraction(1, 1) / lam, 24)
    ln2_lo, _ = atanh_ln_bounds(Fraction(2, 1), 24)
    c4c_sq_ub = 8 * ln_inv_hi / ln2_lo
    if c4c_sq_ub >= claimed_ub * claimed_ub:
        fail("8*log_2(1/lam) >= claimed_ub^2")

    # Derived grid constants
    q = pieces * step
    L, R, lo, hi = Fraction(-1, 2), Fraction(5, 6), Fraction(-1, 3), Fraction(2, 3)
    if n % 6 != 0:
        fail("n must be divisible by 6")
    a = Fraction(n, 4 * j0)
    B = Fraction(n, 2 * j1)
    g = B - 2 * a
    r = Fraction(j0, n)
    beta = B - g
    T = q * B / n
    first = n // 2 + j1
    last = (n * 4) // 3
    if last * 3 != 4 * n or not (0 < j0 < j1 and first + q < last):
        fail("grid dimensions invalid")
    knots = [k * T / pieces for k in range(pieces + 1)]

    # 1. Geometry, quadratic S-proxy, chord allowance (<3), Phi''(t) < 0
    A_lo = g * r + lo - kappa
    A_hi = g * L + lo + kappa
    if not (alpha2 > 0 and alpha1 + 2 * alpha2 * A_hi < 0 and eps_pos > 0 and eps_neg > 0):
        fail("quadratic S-proxy signs invalid")
    if not (c0p > 0 and c1p > 0 and c0m > 0 and c1m > 0):
        fail("chi signs invalid")
    p1 = alpha0 + alpha1 * lo + alpha2 * lo * lo
    p2 = (alpha1 + 2 * alpha2 * lo) * g
    p3 = alpha2 * g * g
    s_slope_min = alpha1 + 2 * alpha2 * A_lo

    def quad_in_s(c0A: Fraction, c1A: Fraction, c2A: Fraction):
        return (
            (c0A - c1A / 3 + c2A / 9) / (4 * lam),
            (c1A * g - 2 * c2A * g / 3) / (4 * lam),
            (c2A * g * g) / (4 * lam),
        )

    q0_p, q1_p_pos, q2_p = quad_in_s(b0_sl + kappa * b1_sl / 3, b1_sl + 2 * kappa * b2_sl / 3, b2_sl)
    q0_m, q1_m_pos, q2_m = quad_in_s(b0_sl, b1_sl, b2_sl)
    q1_p_neg = q1_p_pos + kappa * s_slope_min / (4 * lam)
    q1_m_neg = q1_m_pos + kappa * s_slope_min / (4 * lam)
    if q2_p >= 0 or q2_m >= 0:
        fail("Q_+, Q_- must be concave")
    Q_max = max(q0_p + q1_p_neg * A_lo + q2_p * A_lo * A_lo, q0_p + q1_p_neg * A_hi + q2_p * A_hi * A_hi)
    s_vtx = -q1_p_neg / (2 * q2_p)
    if A_lo <= s_vtx <= A_hi:
        Q_max = max(Q_max, q0_p + q1_p_neg * s_vtx + q2_p * s_vtx * s_vtx)
    c_cub = Q_max / (2 * lam)

    if not (Fraction(2, 3) < a < Fraction(7, 10) and Fraction(-17, 100) < g < Fraction(-4, 25) and 0 < T < Fraction(11, 1000)):
        fail("a, g, T out of range")
    if not (0 <= d0 < Fraction(1, 32) and c0_m <= 0):
        fail("d0, c0_m out of range")

    def b_of(tv: Fraction) -> Fraction:
        return B * (1 - 3 * tv) - 6 * d0 * (1 - tv / T)

    b_t0 = b_of(Fraction(0))
    b_tT = b_of(T)
    if not (Fraction(113, 100) < b_tT < b_t0 < B < Fraction(6, 5) and 3 * B - 6 * d0 / T > 0):
        fail("b(t) range invalid")
    x_min_mark = min(Fraction(1, 2) / B, (Fraction(1, 2) - 4 * d0) / B)
    if not (x_min_mark > Fraction(2, 5) and 2 * c0_m >= -kappa * x_min_mark and abs(2 * c0_m) <= kappa):
        fail("marked memory legality failed")
    for te in (Fraction(0), T):
        dv = d0 * (1 - te / T)
        cv = c0_m * (1 - te / T)
        bv = b_of(te)
        if not ((Fraction(1, 2) + T + 2 * dv) / bv < hi and (Fraction(1, 2) + 2 * dv) / bv <= Fraction(1, 2) and 4 * dv < Fraction(1, 2)):
            fail("t_end bounds failed")
        for sig in (1, -2):
            pl = sig * cv
            xsp = (Fraction(1, 2) + 2 * sig * dv) / bv
            if not (g * lo + 2 * pl + lo > L and -2 * g * xsp + hi - 4 * pl < R and -g * sig * te / 2 + pl > Fraction(-1, 4)):
                fail("marked domain preservation failed")
            if not (A_lo < g * lo + 2 * sig * cv + lo < A_hi):
                fail("marked A_lo_t out of [A_lo, A_hi]")
    if not (Fraction(9, 25) < r == Fraction(1, 1) / (2 * (B - g)) < Fraction(37, 100)):
        fail("r identity failed")
    if not (kappa < -g / (2 * B) and -g / (2 * B) + kappa < Fraction(1, 12)):
        fail("kappa range failed")
    plat = (Fraction(1, 2) + T) / B
    if not (
        plat <= g * r + lo + 1 - kappa
        and lo + 1 + kappa <= R
        and plat <= -2 * lo - 2 * kappa
        and -2 * (g * r + lo) + 2 * kappa <= R
        and -2 * (g * (-kappa / (B - g)) + lo - kappa) <= R
    ):
        fail("plateau cancellation bounds failed")
    x_star = (r - hi) / B
    x_Uj = (Fraction(1, 1) / (2 * B) - hi) / B
    x_dag = (hi - r) / (2 * B)
    i_star = floor_q((x_star - L) * n)
    i_Uj = floor_q((x_Uj - L) * n)
    i_dag = floor_q((x_dag - L) * n)
    if len({i_star, i_Uj, i_dag}) != 3:
        fail("jump cells not distinct")
    i_lo = floor_q((A_lo - L) * n)
    i_hi = ceil_q((A_hi - L) * n)
    if not (b2_sl < 0 and b1_sl + 2 * b2_sl * (L + Fraction(i_hi, n)) > 0):
        fail("M(s) slope envelope concavity/monotonicity failed")
    if c0m - c1m * (1 + (B + g) / beta) * kappa <= 0:
        fail("Psi_{chi,-} positivity failed")
    for sv in (L, Fraction(0), r):
        qp_v = q0_p + (q1_p_neg if sv < 0 else q1_p_pos) * sv + q2_p * sv * sv
        qm_v = q0_m + (q1_m_neg if sv < 0 else q1_m_pos) * sv + q2_m * sv * sv
        if qp_v <= 0 or qm_v <= 0:
            fail("Q_+, Q_- nonpositive")

    # Tighter Lipschitz < 3 & chord allowance
    lip_lhs = Fraction(3, 2) * B * B * Fraction(108, 100) + Fraction(1, 2) * beta * B * B * c0p + Fraction(18, 100)
    if lip_lhs >= 3:
        fail("Lip((R_B*W)') >= 3")
    if Fraction(3, 8 * n * n) > Fraction(3, 20) * (aux - lam):
        fail("smooth cell chord allowance failed")
    if B * delta_H_max / 2 >= Fraction(20, 10**6):
        fail("U_jump >= 20/10^6")
    if Fraction(3, 8 * n * n) + Fraction(20, 10**6 * 4 * n) > Fraction(2, 5) * (aux - lam):
        fail("U_jump chord allowance failed")
    if Fraction(3, 8 * n * n) + Fraction(1, 10**6 * 4 * n) > Fraction(3, 4) * (aux - lam):
        fail("x_dagger chord allowance failed")

    # Marked sigma-asymmetric concavity Phi''(t) < 0
    b_min = b_tT
    if hi - b_t0 / 3 - 2 * d0 <= Fraction(1, 4):
        fail("z_lo bound failed")
    bp_abs = 3 * B - 6 * d0 / T
    betap = B
    betam = B - 6 * d0 / T
    wb2 = Fraction(2, 3) * betap * betap + Fraction(1, 3) * betam * betam
    cb = Fraction(2, 5) - (-g) * Fraction(42, 100) / (2 * b_min)
    if cb <= Fraction(1, 3):
        fail("boundary coeff <= 1/3")
    neg_lb = Fraction(3, 4) * cb * wb2 / lam
    if (Fraction(1, 2) + 2 * (d0 + abs(c0_m))) / (b_min - g) >= Fraction(2, 5):
        fail("x_kink_max >= 2/5")
    dp_abs = d0 / T
    cp_abs = abs(c0_m) / T
    kgap = 6 * (d0 + abs(c0_m)) / (b_min - g)
    tv_ub = (
        Fraction(3, 4)
        * ((-g) * bp_abs / b_min)
        * Fraction(42, 100)
        * (bp_abs * Fraction(61, 450) + Fraction(4, 3) * dp_abs * kgap)
        / lam
    )
    cb_ub = cp_abs * (abs(betam) + betap) * Fraction(42, 100) / lam
    if tv_ub + cb_ub + Fraction(1, 20) + 2 * lam * bp_abs / 64 >= neg_lb:
        fail("Phi''(t) < 0 concavity check failed")

    # 2. Decode w_ord from w_ord_first + w_ord_deltas & validate h_knots
    w_first = parse_bounded_int(get_req(cert, "w_ord_first", "cert"), 0, unit, "w_ord_first")
    w_deltas_raw = get_req(cert, "w_ord_deltas", "cert")
    hk_raw = get_req(cert, "h_knots", "cert")
    if not isinstance(w_deltas_raw, list) or len(w_deltas_raw) != first:
        fail("w_ord_deltas length mismatch")
    if not isinstance(hk_raw, list) or len(hk_raw) != pieces + 1:
        fail("h_knots length mismatch")
    w_ord = [w_first]
    cur_w = w_first
    for k_i, dv_raw in enumerate(w_deltas_raw):
        dv = parse_bounded_int(dv_raw, -unit, unit, "w_delta")
        cur_w += dv
        if cur_w < 0 or cur_w > unit:
            fail("w_ord outside [0, unit]")
        w_ord.append(cur_w)
    h_knots = [parse_bounded_int(hv, 0, unit, "h_knots") for hv in hk_raw]
    if min(w_ord) * 20 < 3 * unit or max(w_ord) > unit:
        fail("3/20 <= W <= 1 failed")
    if min(h_knots) * 20 < 3 * unit or max(h_knots) > unit or h_knots[-1] != unit:
        fail("3/20 <= H <= 1 failed")
    delta_H = Fraction(h_knots[0] - w_ord[-1], unit)
    if delta_H < 0 or delta_H > delta_H_max:
        fail("0 <= Delta_H <= delta_H_max failed")

    u_cell = list(w_ord[:first])
    v_cell = list(w_ord[1 : first + 1])
    for ha, hb in zip(h_knots, h_knots[1:]):
        if (hb - ha) % step != 0:
            fail("h_knots increment not divisible by step")
        inc = (hb - ha) // step
        for k_s in range(step):
            u_cell.append(ha + k_s * inc)
            v_cell.append(ha + (k_s + 1) * inc)
    rem = last - len(u_cell)
    if rem <= 0:
        fail("no plateau cells")
    u_cell.extend([unit] * rem)
    v_cell.extend([unit] * rem)

    max_cell_diff = max(abs(v_c - u_c) for u_c, v_c in zip(u_cell, v_cell))
    if n * max_cell_diff * 100 > 108 * unit:
        fail("cellwise Lip > 108/100")
    if 5 * min(w_ord[(3 * n) // 4 :]) < 4 * unit or 5 * min(h_knots) < 4 * unit:
        fail("W, H >= 4/5 on [1/4, 5/6] failed")
    if 5 * w_ord[i_Uj] < 2 * unit or 5 * w_ord[i_Uj + 1] < 2 * unit:
        fail("W >= 2/5 on x_{U,jump} cell failed")
    if 4 * w_ord[i_dag] < 3 * unit or 4 * w_ord[i_dag + 1] < 3 * unit:
        fail("W >= 3/4 on x_dagger cell failed")

    # 3. Continuum check #1: quadratic slope envelope on [A_lo, A_hi]
    if i_hi >= first or i_lo < 0:
        fail("[A_lo, A_hi] out of unmarked grid")
    for k_i in range(i_lo, i_hi):
        if w_ord[k_i + 1] < w_ord[k_i]:
            fail("W' >= 0 failed on [A_lo, A_hi]")
        sk = L + Fraction(k_i, n)
        if (w_ord[k_i + 1] - w_ord[k_i]) * n > (b0_sl + b1_sl * sk + b2_sl * sk * sk) * unit:
            fail("quadratic slope envelope failed")
    if max(w_ord[i_lo : i_hi + 1]) * 100 > 42 * unit:
        fail("W <= 42/100 on [A_lo, A_hi] failed")

    def eval_W(sv: Fraction) -> Fraction:
        z = n * (sv - L)
        idx = floor_q(z)
        fr = z - idx
        if idx < 0 or idx >= first:
            fail("eval_W out of bounds")
        return (w_ord[idx] + fr * (w_ord[idx + 1] - w_ord[idx])) / unit

    def eval_S(sv: Fraction) -> Fraction:
        return (eval_W(g * sv + lo) + kappa * sv * (p1 + p2 * sv + p3 * sv * sv)) / (2 * lam)

    # 4. Continuum check #2: quadratic S-proxy residual with exact cubic sag
    ylo, yhi = g * A_hi + lo, g * A_lo + lo
    ks0 = ceil_q((ylo - L) * n)
    ks1 = floor_q((yhi - L) * n)
    bpts = [A_lo, A_hi] + [(L + Fraction(k_i, n) - lo) / g for k_i in range(ks0, ks1 + 1)]
    M_d2 = 2 * abs(kappa * p2 / (2 * lam) - alpha2) + 6 * abs(kappa * p3 / (2 * lam)) * max(abs(A_lo), abs(A_hi))
    sag_S = M_d2 / (8 * (abs(g) * n) ** 2)
    res_S = max(abs(eval_S(sv) - (alpha0 + alpha1 * sv + alpha2 * sv * sv)) for sv in bpts) + sag_S
    ep_need = res_S / (2 * lam)
    en_need = (res_S + max(eps_pos, eps_neg) * kappa * abs(A_lo) + c_cub * kappa * kappa * A_lo * A_lo) / (2 * lam)
    if ep_need > eps_pos or en_need > eps_neg:
        fail("quadratic S-proxy eps_pos/eps_neg bound failed")

    # 5. Continuum check #3: signed linear-density chi bounds
    A_r = g * r + lo
    W_r = eval_W(A_r)
    kr0 = floor_q((A_r - kappa - L) * n)
    krm = floor_q((A_r - L) * n)
    kr1 = ceil_q((A_r + kappa - L) * n)
    Mp_max = max(Fraction((w_ord[k_i + 1] - w_ord[k_i]) * n, unit) for k_i in range(krm, kr1))
    mm_min = min(Fraction((w_ord[k_i + 1] - w_ord[k_i]) * n, unit) for k_i in range(kr0, krm + 1))
    yc0, yc1 = g * (A_r + kappa) + lo, g * (A_r - kappa) + lo
    kc0 = ceil_q((yc0 - L) * n)
    kc1 = floor_q((yc1 - L) * n)
    cpts = [A_r - kappa, A_r + kappa] + [(L + Fraction(k_i, n) - lo) / g for k_i in range(kc0, kc1 + 1)]
    sag_S_chi = (2 * abs(p2) + 6 * abs(p3) * max(abs(A_r - kappa), abs(A_r + kappa))) * kappa / (2 * lam * 8 * (abs(g) * n) ** 2)
    S_chi_max = max(eval_S(u_v) for u_v in cpts) + sag_S_chi
    if (W_r + kappa * (r + kappa / beta) * S_chi_max) / (2 * lam) > c0p:
        fail("c_chi0_p bound failed")
    if Mp_max / (4 * lam) > c1p:
        fail("c_chi1_p bound failed")
    if (W_r + kappa * r * S_chi_max) / (2 * lam) > c0m:
        fail("c_chi0_m bound failed")
    if c1m > mm_min / (4 * lam):
        fail("c_chi1_m lower-slope bound failed")

    # 6. Continuum check #4: x_* jump elimination, x_dagger jump <= 1e-6, H' <= 1/64
    S_r = eval_S(r)
    Q_p_r = q0_p + q1_p_pos * r + q2_p * r * r
    if c0p < S_r + eps_pos * kappa * r or c1p < Q_p_r:
        fail("x_* jump elimination failed")
    h_dag = 2 * kappa * x_dag
    dag_jump = (B / 2) * ((c0p - S_r) * h_dag + (c1p - Q_p_r) * h_dag * h_dag)
    if dag_jump > Fraction(1, 10**6):
        fail("x_dagger jump > 1/10^6")
    max_H_sl = max(Fraction(hb - ha, unit) / (T / pieces) for ha, hb in zip(h_knots, h_knots[1:]))
    if max_H_sl > Fraction(1, 64):
        fail("H' > 1/64")

    # 7. Exact cumulative primitives (s1, s2, s3) + all 19 mark knot inequalities G_hat(t_k) >= lam * H(t_k)
    s1 = [0] * (last + 1)
    s2 = [0] * (last + 1)
    s3 = [0] * (last + 1)
    for idx in range(last):
        u_i = u_cell[idx]
        v_i = v_cell[idx]
        s3[idx + 1] = s3[idx] + 4 * s2[idx] + 6 * s1[idx] + 3 * u_i + v_i
        s2[idx + 1] = s2[idx] + 3 * s1[idx] + 2 * u_i + v_i
        s1[idx + 1] = s1[idx] + u_i + v_i

    def at(xv: Fraction):
        z = n * (xv - L)
        idx = floor_q(z)
        t_f = z - idx
        if idx == last and t_f == 0:
            return (
                Fraction(s1[last], 2 * n * unit),
                Fraction(s2[last], 6 * n * n * unit),
                Fraction(s3[last], 24 * n * n * n * unit),
            )
        if idx < 0 or idx >= last:
            fail("primitive index out of bounds")
        u_i = u_cell[idx]
        d_i = v_cell[idx] - u_i
        pv = s1[idx] + 2 * u_i * t_f + d_i * t_f * t_f
        hv = s2[idx] + 3 * s1[idx] * t_f + 3 * u_i * t_f * t_f + d_i * (t_f**3)
        jv = s3[idx] + 4 * s2[idx] * t_f + 6 * s1[idx] * t_f * t_f + 4 * u_i * (t_f**3) + d_i * (t_f**4)
        return pv / (2 * n * unit), hv / (6 * n * n * unit), jv / (24 * n * n * n * unit)

    def edges_sigma(xv: Fraction, bv: Fraction, dv: Fraction, cv: Fraction, sig: int):
        ze = bv * xv - 2 * sig * dv
        sh = (bv - g) * xv - 2 * sig * (dv + cv)
        Av = max(g * xv + 2 * sig * cv, ze - Fraction(1, 2)) + lo
        Uv = Av + 1 + min(Fraction(0), sh)
        Dv = -2 * Av
        Ev = Dv - 2 * min(Fraction(1, 2), max(Fraction(0), sh))
        if not (L < Av < Uv < R and L < Ev <= Dv < R):
            fail("edges outside I")
        return Av, Uv, Dv, Ev, sh

    def chi_pos(ai: Fraction, bi: Fraction, h: Fraction) -> Fraction:
        if h <= 0:
            return Fraction(0)
        v_ = max(Fraction(0), min(h / beta, ai - r))
        w_ = max(Fraction(0), min(h / beta, bi - r))
        if w_ <= v_:
            return Fraction(0)
        k0 = c0p * h + c1p * h * h
        k1 = -c0p * beta + c1p * (2 * g) * h
        k2 = -c1p * (B + g) * beta
        return k0 * (w_ - v_) + k1 * (w_ * w_ - v_ * v_) / 2 + k2 * (w_**3 - v_**3) / 3

    def chi_neg(ai: Fraction, bi: Fraction, ta: Fraction) -> Fraction:
        if ta <= 0:
            return Fraction(0)
        v_ = max(Fraction(0), min(ta / beta, r - bi))
        w_ = max(Fraction(0), min(ta / beta, r - ai))
        if w_ <= v_:
            return Fraction(0)
        k0 = c0m * ta - c1m * ta * ta
        k1 = -c0m * beta - c1m * (2 * g) * ta
        k2 = c1m * (B + g) * beta
        return k0 * (w_ - v_) + k1 * (w_ * w_ - v_ * v_) / 2 + k2 * (w_**3 - v_**3) / 3

    def avg_prim(xv: Fraction, yv: Fraction) -> Fraction:
        px, hx, _ = at(xv)
        return px if xv == yv else (at(yv)[1] - hx) / (yv - xv)

    def pmom(xv: Fraction, yv: Fraction, px: Fraction, py: Fraction, pw: int, deg: int) -> Fraction:
        m_ = (py - px) / (yv - xv)
        c_ = px - m_ * xv
        if deg == 1:
            return m_ * (yv ** (pw + 2) - xv ** (pw + 2)) / (pw + 2) + c_ * (yv ** (pw + 1) - xv ** (pw + 1)) / (pw + 1)
        if deg == 2:
            return (
                m_ * m_ * (yv ** (pw + 3) - xv ** (pw + 3)) / (pw + 3)
                + 2 * m_ * c_ * (yv ** (pw + 2) - xv ** (pw + 2)) / (pw + 2)
                + c_ * c_ * (yv ** (pw + 1) - xv ** (pw + 1)) / (pw + 1)
            )
        if deg == 3:
            return (
                (m_**3) * (yv ** (pw + 4) - xv ** (pw + 4)) / (pw + 4)
                + 3 * m_ * m_ * c_ * (yv ** (pw + 3) - xv ** (pw + 3)) / (pw + 3)
                + 3 * m_ * c_ * c_ * (yv ** (pw + 2) - xv ** (pw + 2)) / (pw + 2)
                + (c_**3) * (yv ** (pw + 1) - xv ** (pw + 1)) / (pw + 1)
            )
        if deg == 4:
            return (
                (m_**4) * (yv ** (pw + 5) - xv ** (pw + 5)) / (pw + 5)
                + 4 * (m_**3) * c_ * (yv ** (pw + 4) - xv ** (pw + 4)) / (pw + 4)
                + 6 * m_ * m_ * c_ * c_ * (yv ** (pw + 3) - xv ** (pw + 3)) / (pw + 3)
                + 4 * m_ * (c_**3) * (yv ** (pw + 2) - xv ** (pw + 2)) / (pw + 2)
                + (c_**4) * (yv ** (pw + 1) - xv ** (pw + 1)) / (pw + 1)
            )
        fail("unsupported pmom degree")

    def boole_deg5(fn, xv: Fraction, yv: Fraction) -> Fraction:
        h_ = (yv - xv) / 4
        return (yv - xv) * (7 * fn(xv) + 32 * fn(xv + h_) + 12 * fn(xv + 2 * h_) + 32 * fn(xv + 3 * h_) + 7 * fn(yv)) / 90

    area_H = sum((ha + hb for ha, hb in zip(h_knots, h_knots[1:])), 0) * T / (2 * pieces * unit)

    def corr_sub(xv: Fraction, yv: Fraction, bv: Fraction, dv: Fraction, cv: Fraction, sig: int) -> Fraction:
        mid = (xv + yv) / 2
        Ax, Ux, _, Ex, _ = edges_sigma(xv, bv, dv, cv, sig)
        Ay, Uy, _, Ey, _ = edges_sigma(yv, bv, dv, cv, sig)
        _, _, _, _, shm = edges_sigma(mid, bv, dv, cv, sig)
        hh = shm > 0
        xp = mid > 0
        tpx, tpy = min(r, Ux), min(r, Uy)
        E0x, E0y = min(r, Ex), min(r, Ey)
        if not (Ax < 0 and Ay < 0 and tpx > 0 and tpy > 0):
            fail("low branch straddle check failed")
        if not ((xv >= 0 and yv >= 0) or (xv <= 0 and yv <= 0)):
            fail("x sign constancy failed")
        if hh and not ((E0x >= 0 and E0y >= 0) or (E0x <= 0 and E0y <= 0)):
            fail("E0 sign constancy failed")
        d2 = (yv * yv - xv * xv) / 2
        d3 = (yv**3 - xv**3) / 3

        def momF(px: Fraction, py: Fraction) -> Fraction:
            m_ = (py - px) / (yv - xv)
            v_ = g * px + lo
            if m_ != 0:
                _, hx, jx = at(v_)
                _, hy, jy = at(g * py + lo)
                ssl = g * m_
                mass = (yv * hy - xv * hx) / ssl - (jy - jx) / (ssl * ssl)
            else:
                mass = d2 * at(v_)[0]
            return (
                mass / g
                + kappa
                * (
                    p1 * pmom(xv, yv, px, py, 1, 2) / 2
                    + p2 * pmom(xv, yv, px, py, 1, 3) / 3
                    + p3 * pmom(xv, yv, px, py, 1, 4) / 4
                )
            ) / (2 * lam)

        lin_int = kappa * (momF(tpx, tpy) - momF(Ax, Ay) - momF(r, r) + momF(E0x, E0y)) / 2
        if xp:
            q0l, q1nl, q1pl, q2l = q0_m, q1_m_neg, q1_m_pos, q2_m
            q0h, q1nh, q1ph, q2h = q0_p, q1_p_neg, q1_p_pos, q2_p
        else:
            q0l, q1nl, q1pl, q2l = q0_p, q1_p_neg, q1_p_pos, q2_p
            q0h, q1nh, q1ph, q2h = q0_m, q1_m_neg, q1_m_pos, q2_m
        lQi = (
            q0l * (pmom(xv, yv, tpx, tpy, 2, 1) - pmom(xv, yv, Ax, Ay, 2, 1))
            - (q1nl / 2) * pmom(xv, yv, Ax, Ay, 2, 2)
            + (q1pl / 2) * pmom(xv, yv, tpx, tpy, 2, 2)
            + (q2l / 3) * (pmom(xv, yv, tpx, tpy, 2, 3) - pmom(xv, yv, Ax, Ay, 2, 3))
        )
        hQi = Fraction(0)
        if hh:
            if E0x >= 0 and E0y >= 0:
                hQi = (
                    q0h * (r * d3 - pmom(xv, yv, E0x, E0y, 2, 1))
                    + (q1ph / 2) * (r * r * d3 - pmom(xv, yv, E0x, E0y, 2, 2))
                    + (q2h / 3) * (r**3 * d3 - pmom(xv, yv, E0x, E0y, 2, 3))
                )
            else:
                hQi = (
                    q0h * (r * d3 - pmom(xv, yv, E0x, E0y, 2, 1))
                    - (q1nh / 2) * pmom(xv, yv, E0x, E0y, 2, 2)
                    + (q1ph / 2) * r * r * d3
                    + (q2h / 3) * (r**3 * d3 - pmom(xv, yv, E0x, E0y, 2, 3))
                )
        qtot = kappa * kappa * (lQi / 2 + hQi)

        def chat(xt: Fraction) -> Fraction:
            At, Ut, Dt, Et, sht = edges_sigma(xt, bv, dv, cv, sig)
            if xt <= 0:
                return chi_pos(At, Ut, -kappa * xt) / 2 + (chi_neg(Et, Dt, -2 * kappa * xt) / 4 if sht > 0 else Fraction(0))
            return chi_neg(At, Ut, kappa * xt) / 2 + (chi_pos(Et, Dt, 2 * kappa * xt) / 4 if sht > 0 else Fraction(0))

        ctot = boole_deg5(chat, xv, yv)
        sgx = Fraction(1) if xp else Fraction(-1)
        el = eps_neg if xp else eps_pos
        eh = eps_pos if xp else eps_neg
        la = sgx * (pmom(xv, yv, Ax, Ay, 1, 2) + pmom(xv, yv, tpx, tpy, 1, 2)) / 2
        ha_ = Fraction(0)
        if hh:
            if E0x >= 0 and E0y >= 0:
                ha_ = sgx * (r * r * d2 - pmom(xv, yv, E0x, E0y, 1, 2)) / 2
            else:
                ha_ = sgx * (r * r * d2 + pmom(xv, yv, E0x, E0y, 1, 2)) / 2
        mtot = kappa * kappa * (el * la / 2 + eh * ha_ / 2)
        cbt = Fraction(0)
        if xp:
            cbt += c_cub * (kappa**3) * (pmom(xv, yv, tpx, tpy, 1, 3) - pmom(xv, yv, Ax, Ay, 1, 3)) / 6
        if hh and not xp:
            cbt += c_cub * (kappa**3) * (-(r**3 * d2 - pmom(xv, yv, E0x, E0y, 1, 3))) / 6
        return lin_int - qtot - ctot - mtot - cbt

    vals_lam = []
    for tv in knots:
        dv = d0 * (1 - tv / T)
        cv = c0_m * (1 - tv / T)
        bv = b_of(tv)
        gc = Fraction(0)
        for sig, wt in ((1, Fraction(2, 3)), (-2, Fraction(1, 3))):
            xsp = (Fraction(1, 2) + 2 * sig * dv) / bv
            x0 = 2 * sig * (dv + cv) / (bv - g)
            xk = (Fraction(1, 2) + 2 * sig * (dv + cv)) / (bv - g)
            xUr = (r - hi + 2 * sig * dv) / bv
            xUrp = (r - hi + 2 * sig * dv) / (bv + kappa / beta)
            xEr = (hi - r + 4 * sig * dv) / (2 * bv)
            xErp = (hi - r + 4 * sig * dv) / (2 * (bv + kappa / beta))
            xE0 = (hi + 4 * sig * dv) / (2 * bv)
            pts_k = sorted(set([lo, xsp] + [pt for pt in (xUr, xUrp, Fraction(0), x0, xErp, xEr, xE0, xk) if lo < pt < xsp]))
            mass = hi + (area_H - Fraction(1, 2) - 2 * sig * dv - T) / bv
            for xa, xb in zip(pts_k, pts_k[1:]):
                Ax, Ux, Dx, Ex, _ = edges_sigma(xa, bv, dv, cv, sig)
                Ay, Uy, Dy, Ey, _ = edges_sigma(xb, bv, dv, cv, sig)
                bi = (xb - xa) * (2 * (avg_prim(Ux, Uy) - avg_prim(Ax, Ay)) + avg_prim(Dx, Dy) - avg_prim(Ex, Ey)) / 4
                mass += (bi + corr_sub(xa, xb, bv, dv, cv, sig)) / lam
            gc += wt * mass
        vals_lam.append(Fraction(3, 4) * gc)

    for v_k, hk in zip(vals_lam, h_knots):
        if v_k * unit < lam * hk:
            fail("mark knot inequality G_hat(t_k) >= lam * H(t_k) failed")
    g_T = vals_lam[-1]

    # 8. Exact streaming ordinary fixed-point check R_B^* W >= aux * W on ALL 135,829 nodes!
    den = lcm(3, B.denominator, g.denominator)
    den2 = den * den
    den4 = den2 * den2

    def loc(xv: Fraction, d_scale: int):
        tv = n * (xv - L) * d_scale
        if tv.denominator != 1:
            fail("non-exact grid locate")
        return divmod(tv.numerator, d_scale)

    def pval(idx: int, ti: int, di: int) -> int:
        if idx == last and ti == 0:
            return di * di * s1[last]
        u_i = u_cell[idx]
        return di * di * s1[idx] + 2 * di * ti * u_i + ti * ti * (v_cell[idx] - u_i)

    def qint_quad(u_v: Fraction, ut: Fraction, q0: Fraction, q1n: Fraction, q1p: Fraction, q2: Fraction) -> Fraction:
        nl, nh = min(u_v, Fraction(0)), min(ut, Fraction(0))
        pl, ph = max(u_v, Fraction(0)), max(ut, Fraction(0))
        return q0 * (ut - u_v) + q1n * (nh * nh - nl * nl) / 2 + q1p * (ph * ph - pl * pl) / 2 + q2 * (ut**3 - u_v**3) / 3

    def abs_int(u_v: Fraction, ut: Fraction) -> Fraction:
        fa_u = u_v * u_v / 2 if u_v >= 0 else -u_v * u_v / 2
        fa_t = ut * ut / 2 if ut >= 0 else -ut * ut / 2
        return fa_t - fa_u

    c0_row = Fraction(1, 1) / (8 * n * den2 * aux)
    c1_base = kappa / (8 * lam * g * n * den4 * aux)
    unit_over_aux = Fraction(unit, 1) / aux
    kap2 = kappa * kappa
    kap3 = kap2 * kappa

    for i in range(first + 1):
        xv = L + Fraction(i, n)
        Av, Uv, Dv, Ev, _ = edges_sigma(xv, B, Fraction(0), Fraction(0), 1)
        bA = loc(Av, den)
        bU = loc(Uv, den)
        bD = loc(Dv, den)
        bE = loc(Ev, den)
        tp = min(r, Uv)
        E0 = min(r, Ev)
        i_tp = loc(g * tp + lo, den2)
        i_A = loc(g * Av + lo, den2)
        i_r = loc(g * r + lo, den2)
        i_E0 = loc(g * E0 + lo, den2)
        pF = p1 * (tp * tp - Av * Av - r * r + E0 * E0) / 2 + p2 * (tp**3 - Av**3 - r**3 + E0**3) / 3 + p3 * (tp**4 - Av**4 - r**4 + E0**4) / 4
        if xv <= 0:
            lQ = qint_quad(Av, tp, q0_p, q1_p_neg, q1_p_pos, q2_p)
            hQ = Fraction(0)
            ch = chi_pos(Av, Uv, -kappa * xv) / 2
            mx = eps_pos * abs_int(Av, tp) * kap2 * (-xv) / 2
            cb_t = Fraction(0)
        else:
            lQ = qint_quad(Av, tp, q0_m, q1_m_neg, q1_m_pos, q2_m)
            hQ = qint_quad(E0, r, q0_p, q1_p_neg, q1_p_pos, q2_p)
            ch = chi_neg(Av, Uv, kappa * xv) / 2 + chi_pos(Ev, Dv, 2 * kappa * xv) / 4
            mx = (eps_neg * abs_int(Av, tp) + eps_pos * abs_int(E0, r)) * kap2 * xv / 2
            cb_t = c_cub * (tp**3 - Av**3) / 3 * kap3 * xv / 2
        c1_row = c1_base * xv
        c2_row = unit_over_aux * (kap2 * xv * pF / (4 * lam) - (lQ / 2 + hQ) * kap2 * xv * xv - ch - mx - cb_t)
        base_sum = 2 * (pval(bU[0], bU[1], den) - pval(bA[0], bA[1], den)) + pval(bD[0], bD[1], den) - pval(bE[0], bE[1], den)
        in_sum = pval(i_tp[0], i_tp[1], den2) - pval(i_A[0], i_A[1], den2) - pval(i_r[0], i_r[1], den2) + pval(i_E0[0], i_E0[1], den2)
        lhs_q = c0_row * base_sum + c1_row * in_sum + c2_row
        if lhs_q < w_ord[i]:
            fail(f"ordinary fixed-point R_B^* W >= aux*W failed at node {i}")

    dw = get_req(cert, "derived_witness", "cert")
    if parse_bounded_int(get_req(dw, "ordinary_grid_nodes", "dw"), 1, 2000000, "dw.nodes") != len(w_ord):
        fail("derived_witness.ordinary_grid_nodes mismatch")
    if parse_bounded_int(get_req(dw, "mark_knots", "dw"), 1, 500, "dw.knots") != len(h_knots):
        fail("derived_witness.mark_knots mismatch")
    if parse_bounded_int(get_req(dw, "slope_envelope_cells", "dw"), 1, 500000, "dw.slcells") != (i_hi - i_lo):
        fail("derived_witness.slope_envelope_cells mismatch")
    if parse_rat(get_req(dw, "strict_gain_vs_main", "dw"), "dw.gain_main") != sota_main - claimed_ub:
        fail("derived_witness.strict_gain_vs_main mismatch")
    if parse_rat(get_req(dw, "strict_gain_vs_pr1055", "dw"), "dw.gain_pr1055") != sota_pr1055 - claimed_ub:
        fail("derived_witness.strict_gain_vs_pr1055 mismatch")
    if parse_rat(get_req(dw, "strict_gain_vs_pr1106", "dw"), "dw.gain_pr1106") != sota_pr1106 - claimed_ub:
        fail("derived_witness.strict_gain_vs_pr1106 mismatch")

    return {
        "sota_sha": sref_sha,
        "n": n,
        "nodes": len(w_ord),
        "knots": len(h_knots),
        "lam": lam,
        "g_T": g_T,
        "delta_H": delta_H,
        "res_S": res_S,
        "claimed_ub": claimed_ub,
        "sota_main": sota_main,
        "sota_pr1055": sota_pr1055,
        "sota_pr1106": sota_pr1106,
        "gain_main": sota_main - claimed_ub,
        "gain_pr1055": sota_pr1055 - claimed_ub,
        "gain_pr1106": sota_pr1106 - claimed_ub,
    }


def expect_reject(name: str, fn) -> None:
    rejected = False
    try:
        fn()
    except VerificationError:
        rejected = True
    if not rejected:
        fail(f"Negative control {name} FAILED TO REJECT")


def shallow_clone(cert):
    c = dict(cert)
    c["parameters"] = dict(cert["parameters"])
    c["sota_reference"] = dict(cert["sota_reference"])
    c["derived_witness"] = dict(cert["derived_witness"])
    return c


def run_negative_controls(base_cert) -> int:
    expect_reject("NC-01_float_literal", lambda: strict_json_loads('{"x": 2.50533}'))
    expect_reject("NC-02_sci_notation", lambda: strict_json_loads('{"x": 1e-10}'))
    expect_reject("NC-03_nan_token", lambda: strict_json_loads('{"x": NaN}'))
    expect_reject("NC-04_nested_dup_key", lambda: strict_json_loads('{"a": {"k": 1, "k": 2}}'))
    expect_reject("NC-05_invalid_unicode", lambda: strict_json_loads('{"s": "\\uZZZZ"}'))
    expect_reject("NC-06_lone_surrogate", lambda: strict_json_loads('{"s": "\\uD800"}'))
    expect_reject("NC-07_non_ascii_digit", lambda: parse_rat("\u0661/2", "nc07"))
    expect_reject("NC-08_superscript_digit", lambda: parse_rat("\u00b2/3", "nc08"))

    c = shallow_clone(base_cert); c["unconditional"] = False
    expect_reject("NC-09_forged_unconditional_false", lambda: verify_cert_obj(c))

    c = shallow_clone(base_cert); c["sota_reference"]["live_pr1055_sota_ub"] = "2/1"
    expect_reject("NC-10_forged_sota_pin", lambda: verify_cert_obj(c))

    c = shallow_clone(base_cert); c["parameters"]["aux"] = "58051844989/100000000000"
    expect_reject("NC-11_chord_allowance_fail", lambda: verify_cert_obj(c))

    c = shallow_clone(base_cert); c["parameters"]["delta_H_max"] = "1/100000"
    expect_reject("NC-12_delta_H_exceeded", lambda: verify_cert_obj(c))

    c = shallow_clone(base_cert); c["parameters"]["b0_sl"] = "1/1"
    expect_reject("NC-13_slope_envelope_fail", lambda: verify_cert_obj(c))

    c = shallow_clone(base_cert); c["parameters"]["eps_pos"] = "1/10000000"
    expect_reject("NC-14_quad_S_proxy_fail", lambda: verify_cert_obj(c))

    c = shallow_clone(base_cert); c["parameters"]["c_chi0_p"] = "1/5"
    expect_reject("NC-15_chi_bound_fail", lambda: verify_cert_obj(c))

    c = shallow_clone(base_cert); c["h_knots"] = list(base_cert["h_knots"]); c["h_knots"][0] += 74 * 10**11
    expect_reject("NC-16_tampered_mark_knot", lambda: verify_cert_obj(c))

    c = shallow_clone(base_cert); c["w_ord_first"] = base_cert["w_ord_first"] + 10**12
    c["w_ord_deltas"] = list(base_cert["w_ord_deltas"]); c["w_ord_deltas"][0] -= 10**12
    expect_reject("NC-17_tampered_ordinary_node", lambda: verify_cert_obj(c))

    c = shallow_clone(base_cert); c["parameters"]["claimed_ub"] = "25053321940/10000000000"
    expect_reject("NC-18_unjustified_ub", lambda: verify_cert_obj(c))

    c = shallow_clone(base_cert); c["derived_witness"]["ordinary_grid_nodes"] = 10**40
    expect_reject("NC-19_huge_int_bounds", lambda: verify_cert_obj(c))

    c = shallow_clone(base_cert); c["parameters"]["eps_neg"] = "2/1000000"
    expect_reject("NC-20_donahue_kappa2_eps_neg_too_small", lambda: verify_cert_obj(c))

    return 20


def main() -> int:
    cert_path = Path(sys.argv[1]) if len(sys.argv) >= 2 else Path(__file__).resolve().parent / "c4c_ub_cert.json"
    try:
        raw_bytes = cert_path.read_bytes()
        cert_sha = hashlib.sha256(raw_bytes).hexdigest()
        text = raw_bytes.decode("utf-8")
        cert = strict_json_loads(text)
        res = verify_cert_obj(cert)
        nc_passed = run_negative_controls(cert)

        print("C_4c UB INDEPENDENT VERIFICATION")
        print(f"CERT_SHA256: {cert_sha}")
        print(f"SOTA_PIN_SHA256: {res['sota_sha']}")
        print("UNCONDITIONAL: true")
        print(f"GRID: n={res['n']} ordinary_nodes={res['nodes']} mark_knots={res['knots']}")
        print(f"LAM_EXACT: {res['lam'].numerator}/{res['lam'].denominator}")
        print(f"G_HAT_T_DEC12: {format_decimal_trunc(res['g_T'], 12)}")
        print(f"DELTA_H_DEC10: {format_decimal_trunc(res['delta_H'], 10)}")
        print(f"RES_S_QUAD_DEC10: {format_decimal_trunc(res['res_S'], 10)}")
        print(f"CLAIMED_UB: {res['claimed_ub'].numerator}/{res['claimed_ub'].denominator}")
        print(f"CLAIMED_UB_DEC12: {format_decimal_trunc(res['claimed_ub'], 12)}")
        print(f"SOTA_MAIN_UB: {res['sota_main'].numerator}/{res['sota_main'].denominator}")
        print(f"SOTA_PR1055_UB: {res['sota_pr1055'].numerator}/{res['sota_pr1055'].denominator}")
        print(f"SOTA_PR1106_UB: {res['sota_pr1106'].numerator}/{res['sota_pr1106'].denominator}")
        print(f"GAIN_VS_MAIN: {res['gain_main'].numerator}/{res['gain_main'].denominator}")
        print(f"GAIN_VS_PR1055: {res['gain_pr1055'].numerator}/{res['gain_pr1055'].denominator}")
        print(f"GAIN_VS_PR1106: {res['gain_pr1106'].numerator}/{res['gain_pr1106'].denominator}")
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
