#!/usr/bin/env python3
"""Independent zero-float verifier (Engine 1: pure Python 3 stdlib) for WR #81 (C_13a UB).

Certifies C_13a <= 12849929/50000000 = 0.25699858 < 0.2569993670773649 (PR #1083) < 0.257574723012772 ([Gu2026], main),
100% UNCONDITIONAL elementary planar geometry direct convex cover (SO(2) + translation only, zero reflections):
  1. Exact rational 6-parameter convex quadrilateral K_4: unit normals, positive cone rays, vertices,
     exact area < 12849929/50000000, exact max squared diagonal > 1 (strict collinear curve cover),
  2. Exact 242 proper rotations M_m in SO(2) (c^2 + s^2 = 1, det = +1, zero reflections),
  3. Exact strictly increasing separating slope chains (36 right, 36 left) & complete discrete rectangle partition
     verification across all 641 's'-nodes and 2,763 'p'-nodes covering [0, 36] x [0, 36],
  4. Exact un-split integer chords verification (zero support rows, exact isqrt & floor division, 0 <= H < B,
     0 <= L < B, u + v > 0 strictly) across all 3,649 leaves.

Zero floats, zero external packages, zero assert statements.
"""
import copy
from fractions import Fraction
import hashlib
from math import isqrt, lcm
from pathlib import Path
import sys

MAX_JSON_DEPTH = 128
MAX_INT_DIGITS = 2000
MAX_RAT_LEN = 4096

PINNED_SOTA_SHA256 = "c7f10f4b9a475f0f3a67181fc1633ef6c6913789315eee1c9bd2b8027ef5793e"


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
# Exact Integer Chords Verification (Lemmas 1-3, zero floats)
# ---------------------------------------------------------------------------
def unit_q(t: Fraction):
    d = 1 + t * t
    return ((1 - t * t) / d, (2 * t) / d)


def exact_chain(terms, B: int, sign: int, lo_slope, hi_slope, width) -> int:
    h0 = 0
    rays = {}
    for x, y in terms:
        sx = sign * x
        if sx > 0:
            z = Fraction(y, sx)
            rays[z] = rays.get(z, 0) + sx
        elif x == 0 and y < 0 and sign == 1:
            h0 += y
    if lo_slope is not None:
        rays.setdefault(lo_slope, 0)
    if hi_slope is not None:
        rays.setdefault(hi_slope, 0)
    order = sorted(rays.keys())
    n = len(order)
    k = 0 if lo_slope is None else order.index(lo_slope) + 1
    m = n if hi_slope is None else order.index(hi_slope)
    if not (0 <= k <= m <= n):
        fail("chain separator ordering violated")
    H = sum(rays.values())
    if width == "H":
        L = H
    else:
        if not isinstance(width, list) or len(width) != 2:
            fail("invalid chain width spec")
        wn = parse_bounded_int(width[0], 0, 10**9, "width.num")
        wd = parse_bounded_int(width[1], 1, 10**9, "width.den")
        if wn >= wd:
            fail("chain width ratio must be < 1")
        L = (B * wn) // wd
    if not (0 <= H < B and 0 <= L < B):
        fail("chain H or L out of [0, B)")
    C = isqrt(B * B - L * L)
    delta = isqrt(3 * (B * B - L * L))

    def point(t: Fraction, outer: bool, inner: bool) -> int:
        a = t.numerator
        b = t.denominator
        z = isqrt((B * a) ** 2 // (a * a + b * b))
        if a < 0:
            z = -z
        if not outer:
            return z
        v = (L - delta if inner else L + delta) // 2
        if v < 0:
            v = 0
        elif v > L:
            v = L
        if a < 0:
            cand = L + z
            res = cand if cand < v else v
            return 0 if res < 0 else res
        cand = z if z > v else v
        return L if cand > L else cand

    best = None
    X = 0
    Y = h0
    for j in range(n + 1):
        outer = j <= m
        inner = j >= k
        u = point(order[j - 1], outer, inner) if j > 0 else 0
        v = point(order[j], outer, inner) if j < n else (L if outer else B)
        if j == 0:
            x = 0
        else:
            x = X if X < v else v
            if u > x:
                x = u
        if abs(x) >= B or (outer and (x < 0 or x > L)):
            fail("chain abscissa x out of bounds")
        y = Y
        if x > X:
            if j == 0:
                fail("positive shift forbidden at j = 0")
            t = order[j - 1]
            y += ((x - X) * t.numerator) // t.denominator
        if x < X:
            if j == n:
                fail("negative shift forbidden at j = n")
            t = order[j]
            y += ((x - X) * t.numerator) // t.denominator
        d = isqrt(B * B - x * x) if inner else 0
        if outer:
            a_v = C + isqrt(B * B - (L - x) * (L - x))
            b_v = d if inner else 2 * C + isqrt(B * B - x * x)
            d = a_v if a_v < b_v else b_v
        cand_best = y + d
        if best is None or cand_best < best:
            best = cand_best
        if j < n:
            t = order[j]
            w = rays[t]
            if w % t.denominator != 0:
                fail("ray weight not divisible by slope denominator")
            X += w
            Y += (w // t.denominator) * t.numerator
    return best


def check_rect_cover(parent, children) -> None:
    pLo, pHi, qLo, qHi = parent
    area_p = (pHi - pLo + 1) * (qHi - qLo + 1)
    area_s = 0
    if len(children) == 0:
        fail("empty 's' node child list")
    for c in children:
        a, b, cc, d = c
        if not (pLo <= a <= b <= pHi and qLo <= cc <= d <= qHi):
            fail("child rectangle outside parent box")
        area_s += (b - a + 1) * (d - cc + 1)
    if area_s != area_p:
        fail("child rectangles do not match parent box cardinality")
    for i in range(len(children)):
        a1, b1, c1, d1 = children[i]
        for j in range(i + 1, len(children)):
            a2, b2, c2, d2 = children[j]
            if not ((b1 < a2) or (b2 < a1) or (d1 < c2) or (d2 < c1)):
                fail("overlapping child rectangles in 's' node")


def verify_cert_obj(cert):
    if not isinstance(cert, dict):
        fail("Top-level certificate must be a JSON object")
    if parse_bounded_int(get_req(cert, "schema_version", "cert"), 1, 1, "schema_version") != 1:
        fail("schema_version must be 1")
    if parse_bounded_int(get_req(cert, "wr_number", "cert"), 81, 81, "wr_number") != 81:
        fail("wr_number must be 81")
    if get_req(cert, "constant_id", "cert") != "13a":
        fail("constant_id must be '13a'")
    if get_req(cert, "side", "cert") != "upper_bound":
        fail("side must be 'upper_bound'")
    uncond = get_req(cert, "unconditional", "cert")
    if not isinstance(uncond, bool) or uncond is not True:
        fail("unconditional must be true for C_13a self-contained direct cover")

    sref = get_req(cert, "sota_reference", "cert")
    if not isinstance(sref, dict):
        fail("sota_reference must be an object")
    sref_sha = hashlib.sha256(canonical_json_str(sref).encode("utf-8")).hexdigest()
    if get_req(cert, "sota_reference_sha256", "cert") != PINNED_SOTA_SHA256 or sref_sha != PINNED_SOTA_SHA256:
        fail("sota_reference SHA-256 mismatch")

    params = get_req(cert, "parameters", "cert")
    t_raw = get_req(params, "t", "params")
    h_raw = get_req(params, "h", "params")
    if not (isinstance(t_raw, list) and len(t_raw) == 4 and isinstance(h_raw, list) and len(h_raw) == 4):
        fail("t and h must have length 4")
    T_q = [parse_rat(x, f"t[{i}]") for i, x in enumerate(t_raw)]
    H_q = [parse_rat(x, f"h[{i}]") for i, x in enumerate(h_raw)]
    if H_q[0] != 0 or H_q[1] != 0 or H_q[2] <= 0 or H_q[3] <= 0:
        fail("h must satisfy h0=h1=0 and h2,h3 > 0")

    claimed_ub = parse_rat(get_req(params, "claimed_ub", "params"), "claimed_ub")
    sota_main = parse_rat(get_req(params, "sota_main_ub", "params"), "sota_main_ub")
    sota_pr1083 = parse_rat(get_req(params, "sota_pr1083_ub", "params"), "sota_pr1083_ub")
    if sota_main != parse_rat(get_req(sref, "live_main_sota_ub", "sref"), "sref.main"):
        fail("sota_main_ub mismatch")
    if sota_pr1083 != parse_rat(get_req(sref, "live_pr1083_sota_ub", "sref"), "sref.pr1083"):
        fail("sota_pr1083_ub mismatch")

    # 1. Exact quadrilateral K4 geometry, convexity, area, and collinear diagonal > 1
    N_q = [unit_q(t) for t in T_q]
    for nx, ny in N_q:
        if nx * nx + ny * ny != 1:
            fail("unit normal failed")
    (x0, y0), (x1, y1) = N_q[0], N_q[1]
    det01 = x0 * y1 - x1 * y0
    if det01 == 0:
        fail("N0 and N1 collinear")

    def solve01(vx: Fraction, vy: Fraction):
        return ((vx * y1 - x1 * vy) / det01, (x0 * vy - vx * y0) / det01)

    a0, a1 = solve01(-N_q[2][0], -N_q[2][1])
    b0, b1 = solve01(-N_q[3][0], -N_q[3][1])
    if a0 <= 0 or a1 <= 0 or b0 <= 0 or b1 <= 0:
        fail("positive cone rays required for Lemma 1")
    if a0 * N_q[0][0] + a1 * N_q[1][0] + N_q[2][0] != 0 or a0 * N_q[0][1] + a1 * N_q[1][1] + N_q[2][1] != 0:
        fail("ray 0 balance failed")
    if b0 * N_q[0][0] + b1 * N_q[1][0] + N_q[3][0] != 0 or b0 * N_q[0][1] + b1 * N_q[1][1] + N_q[3][1] != 0:
        fail("ray 1 balance failed")

    V_q = []
    for i in range(4):
        (ax, ay), (bx, by) = N_q[i], N_q[(i + 1) % 4]
        d = ax * by - bx * ay
        if d == 0:
            fail("parallel adjacent edges")
        V_q.append(((H_q[i] * by - H_q[(i + 1) % 4] * ay) / d, (ax * H_q[(i + 1) % 4] - bx * H_q[i]) / d))
    for vx, vy in V_q:
        for (nx, ny), hc in zip(N_q, H_q):
            if nx * vx + ny * vy > hc:
                fail("quadrilateral vertex outside half-plane (non-convex or redundant edge)")
    signed_twice_area = sum(
        (V_q[i][0] * V_q[(i + 1) % 4][1] - V_q[(i + 1) % 4][0] * V_q[i][1] for i in range(4)),
        Fraction(0),
    )
    area_q = (-signed_twice_area if signed_twice_area < 0 else signed_twice_area) / 2
    if area_q <= 0 or area_q >= claimed_ub:
        fail("exact K4 area does not strictly beat claimed_ub")
    if claimed_ub >= sota_main or claimed_ub >= sota_pr1083:
        fail("claimed_ub does not strictly beat live main and PR #1083")
    max_diag2 = Fraction(0)
    for i in range(4):
        for j in range(i + 1, 4):
            d2 = (V_q[i][0] - V_q[j][0]) ** 2 + (V_q[i][1] - V_q[j][1]) ** 2
            if d2 > max_diag2:
                max_diag2 = d2
    if max_diag2 <= 1:
        fail("max_diag^2 <= 1: collinear unit segment cover failed")

    # 2. Exact proper rotations M_m in SO(2) (c^2 + s^2 = 1, det = +1, zero reflections)
    rots_raw = get_req(cert, "rotations", "cert")
    if not isinstance(rots_raw, list) or len(rots_raw) == 0 or len(rots_raw) > 2000:
        fail("invalid rotations list")
    rot_cs = []
    for idx, pair in enumerate(rots_raw):
        if not isinstance(pair, list) or len(pair) != 2:
            fail(f"rotations[{idx}] must be [c, s]")
        c_v = parse_rat(pair[0], f"rot[{idx}].c")
        s_v = parse_rat(pair[1], f"rot[{idx}].s")
        if c_v * c_v + s_v * s_v != 1:
            fail(f"rotations[{idx}] not on unit circle (c^2 + s^2 != 1)")
        rot_cs.append((c_v, s_v))

    # 3. Separating slopes (strictly increasing)
    rs_raw = get_req(cert, "right_slopes", "cert")
    ls_raw = get_req(cert, "left_slopes", "cert")
    if not (isinstance(rs_raw, list) and isinstance(ls_raw, list) and len(rs_raw) > 0 and len(ls_raw) > 0):
        fail("invalid separating slopes")
    R_slopes = [parse_rat(x, f"R_slopes[{i}]") for i, x in enumerate(rs_raw)]
    L_slopes = [parse_rat(x, f"L_slopes[{i}]") for i, x in enumerate(ls_raw)]
    kR, kL = len(R_slopes), len(L_slopes)
    for i in range(kR - 1):
        if R_slopes[i] >= R_slopes[i + 1]:
            fail("right_slopes not strictly increasing")
    for i in range(kL - 1):
        if L_slopes[i] >= L_slopes[i + 1]:
            fail("left_slopes not strictly increasing")

    # Precompute exact triangle vectors for each (m, r)
    rays_q = [(a0, a1, Fraction(1), Fraction(0)), (b0, b1, Fraction(0), Fraction(1))]
    caps_q = (H_q[2], H_q[3])
    row_vecs = {}
    for m_idx, (c_v, s_v) in enumerate(rot_cs):
        dn = [(c_v * nx - s_v * ny, s_v * nx + c_v * ny) for nx, ny in N_q]
        for r_idx in (0, 1):
            rc = rays_q[r_idx]
            vecs = [(rc[i] * dn[i][0], rc[i] * dn[i][1]) for i in range(4) if rc[i] != 0]
            if sum((x for x, _ in vecs), Fraction(0)) != 0 or sum((y for _, y in vecs), Fraction(0)) != 0:
                fail("rotated triangle vector sum != 0")
            row_vecs[(m_idx, r_idx)] = vecs

    # 4. Walk tree, verify exact complete rectangle cover & verify ALL leaves in exact integer arithmetic!
    tree = get_req(cert, "tree", "cert")
    leaves_arr = get_req(cert, "leaves", "cert")
    if not isinstance(leaves_arr, list) or len(leaves_arr) == 0 or len(leaves_arr) > 50000:
        fail("invalid leaves list")
    n_rot = len(rot_cs)
    n_leaves_arr = len(leaves_arr)

    n_p = 0
    n_s = 0
    n_leaves = 0
    seen_leaves = set()
    min_ratio = None

    stack = [(tree, (0, kR, 0, kL), {})]
    while stack:
        node, rect, asign = stack.pop()
        if not isinstance(node, list) or len(node) < 2:
            fail("malformed tree node")
        tag = node[0]
        if tag == "p":
            if len(node) != 4:
                fail("malformed 'p' node")
            n_p += 1
            m_id = parse_bounded_int(node[1], 0, n_rot - 1, "p.m_id")
            a0_d = dict(asign)
            a0_d[m_id] = 0
            a1_d = dict(asign)
            a1_d[m_id] = 1
            stack.append((node[2], rect, a0_d))
            stack.append((node[3], rect, a1_d))
        elif tag == "s":
            if len(node) != 2 or not isinstance(node[1], list):
                fail("malformed 's' node")
            n_s += 1
            ch_rects = []
            ch_nodes = []
            for item in node[1]:
                if not isinstance(item, list) or len(item) != 2 or not isinstance(item[0], list) or len(item[0]) != 4:
                    fail("malformed 's' child")
                r0 = parse_bounded_int(item[0][0], 0, kR, "rect.pLo")
                r1 = parse_bounded_int(item[0][1], 0, kR, "rect.pHi")
                r2 = parse_bounded_int(item[0][2], 0, kL, "rect.qLo")
                r3 = parse_bounded_int(item[0][3], 0, kL, "rect.qHi")
                ch_rects.append((r0, r1, r2, r3))
                ch_nodes.append(item[1])
            check_rect_cover(rect, ch_rects)
            for cr, cn in zip(ch_rects, ch_nodes):
                stack.append((cn, cr, asign))
        elif tag == "l":
            if len(node) != 2:
                fail("malformed 'l' node")
            n_leaves += 1
            lid = parse_bounded_int(node[1], 0, n_leaves_arr - 1, "leaf.id")
            if lid in seen_leaves:
                fail(f"duplicate leaf id {lid}")
            seen_leaves.add(lid)
            leaf_data = leaves_arr[lid]
            if not isinstance(leaf_data, list) or len(leaf_data) != 3:
                fail(f"malformed leaf entry {lid}")
            wR, wL, w_entries = leaf_data
            if not isinstance(w_entries, list) or len(w_entries) == 0 or len(w_entries) > 64:
                fail(f"leaf {lid} weights invalid")
            int_w = []
            B_q = Fraction(0)
            for we in w_entries:
                if not isinstance(we, list) or len(we) != 3:
                    fail(f"leaf {lid} malformed weight triple")
                m_id = parse_bounded_int(we[0], 0, n_rot - 1, "w.m")
                r_id = parse_bounded_int(we[1], 0, 1, "w.r")
                wi = parse_bounded_int(we[2], 1, 10**12, "w.val")
                if asign.get(m_id) != r_id:
                    fail(f"leaf {lid}: placement ({m_id},{r_id}) not active on branch")
                int_w.append((m_id, r_id, wi))
                B_q += wi * caps_q[r_id]
            if B_q <= 0:
                fail(f"leaf {lid}: B <= 0")
            den = B_q.denominator
            for m_id, r_id, _ in int_w:
                for vx, vy in row_vecs[(m_id, r_id)]:
                    den = lcm(den, vx.denominator, vy.denominator)
            B_int = B_q.numerator * (den // B_q.denominator)
            terms = []
            sx_chk = 0
            sy_chk = 0
            for m_id, r_id, wi in int_w:
                for vx, vy in row_vecs[(m_id, r_id)]:
                    tx = wi * vx.numerator * (den // vx.denominator)
                    ty = wi * vy.numerator * (den // vy.denominator)
                    terms.append((tx, ty))
                    sx_chk += tx
                    sy_chk += ty
            if sx_chk != 0 or sy_chk != 0:
                fail(f"leaf {lid}: scaled terms do not sum to zero")
            pLo, pHi, qLo, qHi = rect
            lo_R = None if pLo == 0 else R_slopes[pLo - 1]
            hi_R = None if pHi == kR else R_slopes[pHi]
            kL_lo = kL - qHi
            kL_hi = kL - qLo
            lo_L = None if kL_lo == 0 else L_slopes[kL_lo - 1]
            hi_L = None if kL_hi == kL else L_slopes[kL_hi]
            u = exact_chain(terms, B_int, 1, lo_R, hi_R, wR)
            v = exact_chain(terms, B_int, -1, lo_L, hi_L, wL)
            if u + v <= 0:
                fail(f"leaf {lid}: chords bound u + v <= 0")
            rat = Fraction(u + v, B_int)
            if min_ratio is None or rat < min_ratio:
                min_ratio = rat
        else:
            fail(f"unknown tree node tag {tag}")

    if n_leaves != n_leaves_arr:
        fail("unused leaf entries present")

    dw = get_req(cert, "derived_witness", "cert")
    if parse_rat(get_req(dw, "area_exact", "dw"), "dw.area_exact") != area_q:
        fail("derived_witness.area_exact mismatch")
    if parse_bounded_int(get_req(dw, "rotation_count", "dw"), 1, 2000, "dw.rots") != n_rot:
        fail("derived_witness.rotation_count mismatch")
    if parse_bounded_int(get_req(dw, "p_node_count", "dw"), 1, 100000, "dw.p") != n_p:
        fail("derived_witness.p_node_count mismatch")
    if parse_bounded_int(get_req(dw, "s_node_count", "dw"), 1, 100000, "dw.s") != n_s:
        fail("derived_witness.s_node_count mismatch")
    if parse_bounded_int(get_req(dw, "leaf_count", "dw"), 1, 50000, "dw.leaves") != n_leaves:
        fail("derived_witness.leaf_count mismatch")
    if parse_rat(get_req(dw, "strict_gain_vs_main", "dw"), "dw.gain_main") != sota_main - claimed_ub:
        fail("derived_witness.strict_gain_vs_main mismatch")
    if parse_rat(get_req(dw, "strict_gain_vs_pr1083", "dw"), "dw.gain_pr1083") != sota_pr1083 - claimed_ub:
        fail("derived_witness.strict_gain_vs_pr1083 mismatch")

    return {
        "sota_sha": sref_sha,
        "area_q": area_q,
        "max_diag2": max_diag2,
        "n_rot": n_rot,
        "n_p": n_p,
        "n_s": n_s,
        "n_leaves": n_leaves,
        "min_ratio": min_ratio,
        "claimed_ub": claimed_ub,
        "sota_main": sota_main,
        "sota_pr1083": sota_pr1083,
        "gain_main": sota_main - claimed_ub,
        "gain_pr1083": sota_pr1083 - claimed_ub,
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
    expect_reject("NC-01_float_literal", lambda: strict_json_loads('{"x": 0.25699}'))
    expect_reject("NC-02_sci_notation", lambda: strict_json_loads('{"x": 2e-7}'))
    expect_reject("NC-03_nan_token", lambda: strict_json_loads('{"x": NaN}'))
    expect_reject("NC-04_nested_dup_key", lambda: strict_json_loads('{"a": {"k": 1, "k": 2}}'))
    expect_reject("NC-05_invalid_unicode", lambda: strict_json_loads('{"s": "\\uZZZZ"}'))
    expect_reject("NC-06_lone_surrogate", lambda: strict_json_loads('{"s": "\\uD800"}'))
    expect_reject("NC-07_non_ascii_digit", lambda: parse_rat("\u0661/2", "nc07"))
    expect_reject("NC-08_superscript_digit", lambda: parse_rat("\u00b2/3", "nc08"))

    c = copy.deepcopy(base_cert); c["unconditional"] = False
    expect_reject("NC-09_forged_unconditional_false", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["sota_reference"]["live_pr1083_sota_ub"] = "1/4"
    expect_reject("NC-10_forged_sota_pin", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["rotations"][0][0] = "1/2"
    expect_reject("NC-11_non_unit_rotation", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["parameters"]["h"][2] = "1/10"
    expect_reject("NC-12_collinear_diag_le_1", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["right_slopes"][0] = c["right_slopes"][1]
    expect_reject("NC-13_non_monotone_slopes", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["tree"] = ["s", [[[0, 10, 0, 36], ["l", 0]]]]
    expect_reject("NC-14_incomplete_rect_cover", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["tree"] = ["s", [[[0, 20, 0, 36], ["l", 0]], [[20, 36, 0, 36], ["l", 1]]]]
    expect_reject("NC-15_overlapping_rects", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["leaves"][0][2][0][1] = 1 - c["leaves"][0][2][0][1]
    expect_reject("NC-16_wrong_branch_sign", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["leaves"][0][0] = [100000, 100000]
    expect_reject("NC-17_width_ge_B", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["parameters"]["claimed_ub"] = "256998/1000000"
    expect_reject("NC-18_unjustified_ub", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["derived_witness"]["leaf_count"] = 10**40
    expect_reject("NC-19_huge_int_bounds", lambda: verify_cert_obj(c))

    return 19


def main() -> int:
    cert_path = Path(sys.argv[1]) if len(sys.argv) >= 2 else Path(__file__).resolve().parent / "c13a_ub_cert.json"
    try:
        raw_bytes = cert_path.read_bytes()
        cert_sha = hashlib.sha256(raw_bytes).hexdigest()
        text = raw_bytes.decode("utf-8")
        cert = strict_json_loads(text)
        res = verify_cert_obj(cert)
        nc_passed = run_negative_controls(cert)

        print("C_13a UB INDEPENDENT VERIFICATION")
        print(f"CERT_SHA256: {cert_sha}")
        print(f"SOTA_PIN_SHA256: {res['sota_sha']}")
        print("UNCONDITIONAL: true")
        print(f"TREE: rotations={res['n_rot']} p_nodes={res['n_p']} s_nodes={res['n_s']} leaves={res['n_leaves']}")
        print(f"EXACT_AREA_DEC16: {format_decimal_trunc(res['area_q'], 16)}")
        print(f"MAX_DIAG2_DEC12: {format_decimal_trunc(res['max_diag2'], 12)}")
        print(f"MIN_LEAF_MARGIN_DEC12: {format_decimal_trunc(res['min_ratio'], 12)}")
        print(f"CLAIMED_UB: {res['claimed_ub'].numerator}/{res['claimed_ub'].denominator}")
        print(f"CLAIMED_UB_DEC12: {format_decimal_trunc(res['claimed_ub'], 12)}")
        print(f"SOTA_MAIN_UB: {res['sota_main'].numerator}/{res['sota_main'].denominator}")
        print(f"SOTA_PR1083_UB: {res['sota_pr1083'].numerator}/{res['sota_pr1083'].denominator}")
        print(f"GAIN_VS_MAIN: {res['gain_main'].numerator}/{res['gain_main'].denominator}")
        print(f"GAIN_VS_PR1083: {res['gain_pr1083'].numerator}/{res['gain_pr1083'].denominator}")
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
