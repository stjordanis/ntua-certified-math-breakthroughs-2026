#!/usr/bin/env python3
"""Independent zero-float verifier (Engine 1: pure Python 3 stdlib) for WR #78 (C_88b UB).

Certifies C_88b <= 3807235707/1000000000 = 3.807235707 < 3.80723573 (PR #1098) < 3.8075 ([Sta25], Adv. Math. 2025)
using 100% peer-reviewed published analytic number theory inputs ([Pol14b], [BW14], [BI17], [Sta25]),
critical-limit Harman sieve optimization, exact 4-simplex duality, and Kuhn 16-subsimplex Hermite-Hadamard convexity.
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

PINNED_THEOREMS_SHA256 = "6b4fe8af905045c3ce5467e426356d77f5a07a015ccc7cc06f061e2882bba6ca"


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
            fail(f"JSON invalid token at offset {self.i}")
        if ch == "f":
            if self.s[self.i : self.i + 5] == "false":
                self.i += 5
                return False
            fail(f"JSON invalid token at offset {self.i}")
        if ch == "n":
            if self.s[self.i : self.i + 4] == "null":
                self.i += 4
                return None
            fail(f"JSON invalid token at offset {self.i}")
        if ch == "-" or ("0" <= ch <= "9"):
            return self.parse_integer()
        fail(f"JSON unexpected character {repr(ch)} at offset {self.i}")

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
                fail(f"JSON invalid hex digit {repr(c)} in unicode escape")
            val = (val << 4) | d
        self.i += 4
        return val

    def parse_string(self) -> str:
        if self.i >= self.n or self.s[self.i] != '"':
            fail("JSON expected '\"'")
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
                    fail(f"JSON invalid escape \\{esc}")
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
            fail(f"JSON invalid integer at offset {start}")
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
            fail(f"JSON expected ',' or ']' at offset {self.i}")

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
                fail(f"JSON expected object key string at offset {self.i}")
            key = self.parse_string()
            if key in obj:
                fail(f"JSON duplicate key {repr(key)}")
            self.skip_ws()
            if self.i >= self.n or self.s[self.i] != ":":
                fail(f"JSON expected ':' after key {repr(key)}")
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
            fail(f"JSON expected ',' or '}}' at offset {self.i}")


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
    fail(f"Unsupported type in canonical JSON: {type(obj).__name__}")


def parse_bounded_int(val, lo: int, hi: int, label: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        fail(f"{label}: expected raw JSON integer")
    if val < lo or val > hi:
        fail(f"{label}: integer out of bounds [{lo}, {hi}]")
    return val


def parse_strict_uint_str(s: str, label: str, allow_zero: bool) -> int:
    if len(s) == 0 or len(s) > MAX_INT_DIGITS:
        fail(f"{label}: invalid digit length")
    if not (s.isascii() and s.isdigit()):
        fail(f"{label}: non-ASCII or non-digit characters in {repr(s)}")
    if len(s) > 1 and s[0] == "0":
        fail(f"{label}: leading zero forbidden in {repr(s)}")
    v = int(s)
    if not allow_zero and v == 0:
        fail(f"{label}: zero forbidden")
    return v


def parse_rat(val, label: str) -> Fraction:
    if not isinstance(val, str):
        fail(f"{label}: expected exact rational string 'p/q'")
    if len(val) == 0 or len(val) > MAX_RAT_LEN:
        fail(f"{label}: rational string length out of bounds")
    if "/" not in val:
        fail(f"{label}: rational string must contain '/'")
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


def exact_det4(mat) -> Fraction:
    m = [[mat[r][c] for c in range(4)] for r in range(4)]
    det = Fraction(1, 1)
    for col in range(4):
        piv = -1
        for r in range(col, 4):
            if m[r][col] != 0:
                piv = r
                break
        if piv < 0:
            return Fraction(0, 1)
        if piv != col:
            m[col], m[piv] = m[piv], m[col]
            det = -det
        pv = m[col][col]
        det *= pv
        for r in range(col + 1, 4):
            if m[r][col] != 0:
                factor = m[r][col] / pv
                for c in range(col, 4):
                    m[r][c] -= factor * m[col][c]
    return det


def enumerate_5_permutations():
    # Generate all 5! = 120 permutations of [1, 2, 3, 4, 5] deterministically
    res = []

    def backtrack(cur, used):
        if len(cur) == 5:
            res.append(tuple(cur))
            return
        for x in range(1, 6):
            if not used[x]:
                used[x] = True
                cur.append(x)
                backtrack(cur, used)
                cur.pop()
                used[x] = False

    backtrack([], [False] * 6)
    return res


def format_decimal_trunc(f: Fraction, digits: int) -> str:
    if f < 0:
        fail("format_decimal_trunc expects nonnegative fraction")
    scale = 10 ** digits
    scaled = (f.numerator * scale) // f.denominator
    int_part = scaled // scale
    frac_part = scaled % scale
    return f"{int_part}.{frac_part:0{digits}d}"


def verify_cert_obj(cert) -> dict:
    root = require_dict(cert, "root")
    if require_str(root.get("schema_version"), "schema_version") != "c88b_ub_cert_v1":
        fail("schema_version mismatch")
    if require_str(root.get("constant_id"), "constant_id") != "88b":
        fail("constant_id mismatch")
    if require_str(root.get("bound_type"), "bound_type") != "upper":
        fail("bound_type mismatch")
    if require_bool(root.get("unconditional"), "unconditional") is not True:
        fail("unconditional must be true for C_88b")

    # 1. Verify hardcoded canonical SHA-256 pin of published peer-reviewed theorem coefficients
    pt = require_dict(root.get("published_theorems"), "published_theorems")
    pt_sha_claimed = require_str(root.get("published_theorems_sha256"), "published_theorems_sha256")
    pt_sha_actual = hashlib.sha256(canonical_json_str(pt).encode("utf-8")).hexdigest()
    if pt_sha_claimed != PINNED_THEOREMS_SHA256:
        fail("published_theorems_sha256 does not match hardcoded pin")
    if pt_sha_actual != PINNED_THEOREMS_SHA256:
        fail("published_theorems canonical SHA-256 mismatch")

    bi17_rhs = parse_rat(pt.get("BI17_Lem1_TypeI_rhs"), "BI17_Lem1_TypeI_rhs")
    bi17_sig = parse_rat(pt.get("BI17_Lem1_TypeI_sigma_coeff"), "BI17_Lem1_TypeI_sigma_coeff")
    bi17_om = parse_rat(pt.get("BI17_Lem1_TypeI_omega_coeff"), "BI17_Lem1_TypeI_omega_coeff")
    bi17_de = parse_rat(pt.get("BI17_Lem1_TypeI_delta_coeff"), "BI17_Lem1_TypeI_delta_coeff")

    pol_iv_om = parse_rat(pt.get("Pol14b_Thm2_8_iv_omega_coeff"), "Pol14b_Thm2_8_iv_omega_coeff")
    pol_iv_de = parse_rat(pt.get("Pol14b_Thm2_8_iv_delta_coeff"), "Pol14b_Thm2_8_iv_delta_coeff")

    pol_v_om = parse_rat(pt.get("Pol14b_Thm2_8_v_omega_coeff"), "Pol14b_Thm2_8_v_omega_coeff")
    pol_v_xi3 = parse_rat(pt.get("Pol14b_Thm2_8_v_xi3_coeff"), "Pol14b_Thm2_8_v_xi3_coeff")
    pol_v_de = parse_rat(pt.get("Pol14b_Thm2_8_v_delta_coeff"), "Pol14b_Thm2_8_v_delta_coeff")
    pol_v_rhs = parse_rat(pt.get("Pol14b_Thm2_8_v_rhs"), "Pol14b_Thm2_8_v_rhs")
    pol_v_wmax = parse_rat(pt.get("Pol14b_Thm2_8_v_omega_max"), "Pol14b_Thm2_8_v_omega_max")

    sta_a_om = parse_rat(pt.get("Sta25_Prop1_a_omega_coeff"), "Sta25_Prop1_a_omega_coeff")
    sta_a_de = parse_rat(pt.get("Sta25_Prop1_a_delta_coeff"), "Sta25_Prop1_a_delta_coeff")
    sta_b_om = parse_rat(pt.get("Sta25_Prop1_b_omega_coeff"), "Sta25_Prop1_b_omega_coeff")
    sta_b_de = parse_rat(pt.get("Sta25_Prop1_b_delta_coeff"), "Sta25_Prop1_b_delta_coeff")
    sta_b_sig = parse_rat(pt.get("Sta25_Prop1_b_sigma_coeff"), "Sta25_Prop1_b_sigma_coeff")
    sta_c_om = parse_rat(pt.get("Sta25_Prop1_c_omega_coeff"), "Sta25_Prop1_c_omega_coeff")
    sta_c_de = parse_rat(pt.get("Sta25_Prop1_c_delta_coeff"), "Sta25_Prop1_c_delta_coeff")
    sta_c_sig = parse_rat(pt.get("Sta25_Prop1_c_sigma_coeff"), "Sta25_Prop1_c_sigma_coeff")
    sota_pinned = parse_rat(pt.get("Sta25_published_sota_ub"), "Sta25_published_sota_ub")

    # 2. Parse witness parameters
    params = require_dict(root.get("parameters"), "parameters")
    omega = parse_rat(params.get("omega"), "omega")
    delta = parse_rat(params.get("delta"), "delta")
    xi1 = parse_rat(params.get("xi1"), "xi1")
    xi2 = parse_rat(params.get("xi2"), "xi2")
    xi3 = parse_rat(params.get("xi3"), "xi3")
    kuhn_n = parse_bounded_int(params.get("kuhn_subdivisions"), 1, 8, "kuhn_subdivisions")
    claimed_ub = parse_rat(params.get("claimed_ub"), "claimed_ub")
    sota_ub = parse_rat(params.get("sota_ub"), "sota_ub")
    if sota_ub != sota_pinned:
        fail("sota_ub does not match pinned [Sta25] value")

    # 3. Dynamically verify ALL 19 analytic number theory & Harman sieve preconditions
    one = Fraction(1, 1)
    half = Fraction(1, 2)
    theta = half + 2 * omega
    lam = one - 2 * xi2
    zeta = one - xi1 - xi2
    eta = xi2 - Fraction(2, 5)

    if not (omega > 0 and delta > 0 and omega < pol_v_wmax):
        fail("Precondition failed: 0 < omega < 1/12 and delta > 0")
    if not (xi1 > 0 and xi2 > 0 and xi3 > 0 and xi1 < xi2 and xi2 + delta < xi3 and xi3 < half):
        fail("Precondition failed: parameter ordering 0 < xi1 < xi2, xi2+delta < xi3 < 1/2")

    # Type I ([BI17] Lemma 5): 4*(1/2 - (xi1 - delta)) + 28*omega + 8*delta < 1
    if not (bi17_sig * (half - (xi1 - delta)) + bi17_om * omega + bi17_de * delta < bi17_rhs):
        fail("Precondition failed: [BI17] Lemma 5 Type I inequality")
    # [BI17] Lemma 5 domain check: 0 <= eta_bi = (theta - 1/2 - 7/300) * 120/17 < 2/95
    eta_bi = (theta - half - Fraction(7, 300)) * Fraction(120, 17)
    if not (Fraction(0, 1) <= eta_bi < Fraction(2, 95)):
        fail("Precondition failed: [BI17] Lemma 5 domain 0 <= eta_bi < 2/95")
    # Type 0 ([BI17] Lemma 3 case 1): theta < 1 - xi2
    if not (theta < one - xi2):
        fail("Precondition failed: [BI17] Lemma 3 Type 0 inequality")
    # Type II ([Sta25] Proposition 1 + [Pol14b] Theorem 2.8(iv))
    if not (sta_a_om * omega + sta_a_de * delta < one):
        fail("Precondition failed: [Sta25] Prop 1 (a) 72*omega + 24*delta < 1")
    if not (sta_b_om * omega + sta_b_de * delta + sta_b_sig * (half - (xi2 - delta)) < one):
        fail("Precondition failed: [Sta25] Prop 1 (b)")
    if not (sta_c_om * omega + sta_c_de * delta + sta_c_sig * (half - (xi2 - delta)) < one):
        fail("Precondition failed: [Sta25] Prop 1 (c)")
    if not (pol_iv_om * omega + pol_iv_de * delta < one):
        fail("Precondition failed: [Pol14b] Thm 2.8(iv)")
    # Type III ([Pol14b] Theorem 2.8(v)): 28*omega + 9*(xi3 + delta) + 8*delta < 4
    if not (pol_v_om * omega + pol_v_xi3 * (xi3 + delta) + pol_v_de * delta < pol_v_rhs):
        fail("Precondition failed: [Pol14b] Thm 2.8(v) Type III inequality")

    # Harman / Buchstab sieve structural inequalities ([BW14], [BI17], [Sta25])
    if not (2 * xi1 + 3 * xi2 < 2):
        fail("Precondition failed: 2*xi1 + 3*xi2 < 2")
    if not (xi1 + 9 * xi2 + delta < 4):
        fail("Precondition failed: xi1 + 9*xi2 + delta < 4")
    if not (2 * xi1 + xi2 > 1):
        fail("Precondition failed: 2*xi1 + xi2 > 1")
    if not (17 * xi2 < 7):
        fail("Precondition failed: 17*xi2 < 7")
    if not (lam > Fraction(1, 10)):
        fail("Precondition failed: 1 - 2*xi2 > 1/10 (Heath-Brown smooth singleton threshold)")
    if not (3 * xi1 + 7 * xi2 < 4):
        fail("Precondition failed: 3*xi1 + 7*xi2 < 4 (alpha2 < zeta redundancy in rho6)")
    if not (eta > 0 and zeta > 0):
        fail("Precondition failed: eta > 0 and zeta > 0")
    # [Sta25] Lemma 20 n3-primality precondition: 4*zeta > 1 (equivalently 4*xi1 + 4*xi2 < 3)
    if not (4 * zeta > one):
        fail("Precondition failed: [Sta25] Lemma 20 requires 4*zeta > 1")

    # 4. Dynamically enumerate all 5! = 120 permutations to prove multiplicity 4 + 20 = 24
    perms = enumerate_5_permutations()
    if len(perms) != 120:
        fail("Internal permutation enumeration count mismatch")
    rho5_count = 0
    rho6_count = 0
    for p in perms:
        # rho5: b1 > b2 > b3 > b4 and b5 > b4
        if p[0] > p[1] and p[1] > p[2] and p[2] > p[3] and p[4] > p[3]:
            rho5_count += 1
        # rho6: b2 > b3, b4 > b3, b6 > b5 (indices 0,1,2,3,4 correspond to p2,p3,p4,p5,p6)
        if p[0] > p[1] and p[2] > p[1] and p[4] > p[3]:
            rho6_count += 1
    total_mult = rho5_count + rho6_count
    if rho5_count != 4 or rho6_count != 20 or total_mult != 24:
        fail("Dynamic permutation multiplicity check failed")

    # 5. Parse and rigorously certify 4-simplex E_sorted(xi2) = conv(v0, v1, v2, v3, v4)
    v_raw = require_list(root.get("simplex_vertices_r4"), "simplex_vertices_r4")
    if len(v_raw) != 5:
        fail("simplex_vertices_r4 must have exactly 5 vertices")
    vs = []
    for r in range(5):
        vr = require_list(v_raw[r], f"vertex[{r}]")
        if len(vr) != 4:
            fail(f"vertex[{r}] must have 4 coordinates")
        coords = [parse_rat(vr[j], f"vertex[{r}][{j}]") for j in range(4)]
        b5 = one - (coords[0] + coords[1] + coords[2] + coords[3])
        for j in range(4):
            if coords[j] <= 0:
                fail(f"vertex[{r}][{j}] must be strictly positive")
        if b5 < lam or b5 <= 0:
            fail(f"vertex[{r}] violates b5 >= 1 - 2*xi2 > 0")
        vs.append(coords)

    # Facet slacks H0=b1-b2, H1=b2-b3, H2=b3-b4, H3=b4-b5, H5=xi2-b1-b2
    # Must be strictly anti-diagonal (positive on col = 4 - r, exact 0 elsewhere)
    # This proves E_sorted(xi2) = conv(v0..v4) identically via exact linear duality!
    anti_diag = []
    for r in range(5):
        b1, b2, b3, b4 = vs[r]
        b5 = one - (b1 + b2 + b3 + b4)
        slacks = [b1 - b2, b2 - b3, b3 - b4, b4 - b5, xi2 - b1 - b2]
        for c in range(5):
            if c == 4 - r:
                if slacks[c] <= 0:
                    fail(f"Facet slack ({r},{c}) must be strictly positive")
                anti_diag.append(slacks[c])
            else:
                if slacks[c] != 0:
                    fail(f"Facet slack ({r},{c}) must vanish exactly")

    # Verify exact barycentric partition of unity:
    # For any x in R^4, lambda_r(x) = H_{4-r}(x) / anti_diag[r] satisfies sum_r lambda_r(x) == 1
    # Check affine linear identity on 5 affinely independent points (0 and 4 standard basis vectors)
    test_pts = [
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(1, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(1, 1)],
    ]
    for pt_x in test_pts:
        b1, b2, b3, b4 = pt_x
        b5 = one - (b1 + b2 + b3 + b4)
        sl = [b1 - b2, b2 - b3, b3 - b4, b4 - b5, xi2 - b1 - b2]
        lam_sum = Fraction(0, 1)
        recon = [Fraction(0, 1)] * 4
        for r in range(5):
            lr = sl[4 - r] / anti_diag[r]
            lam_sum += lr
            for j in range(4):
                recon[j] += lr * vs[r][j]
        if lam_sum != one:
            fail("Barycentric coordinate sum != 1")
        for j in range(4):
            if recon[j] != pt_x[j]:
                fail("Barycentric reconstruction mismatch")

    # 6. Compute exact 4-simplex volume from 4x4 determinant (never hardcoded)
    edge_mat = [[vs[k][j] - vs[0][j] for j in range(4)] for k in range(1, 5)]
    det_val = exact_det4(edge_mat)
    vol = abs(det_val) / 24
    if vol <= 0:
        fail("Degenerate 4-simplex volume")
    vol_formula = Fraction(125, 3456) * (eta ** 4)
    if vol != vol_formula:
        fail("Volume determinant does not match closed-form (125/3456)*eta^4")

    # 7. Exact rational Kuhn-subdivided Hermite-Hadamard convexity upper bound + Jensen lower bound
    # f(b) = exp(-sum log b_i) is strictly convex on R_{>0}^5, so on every equal-volume
    # Kuhn sub-simplex Delta_m of E_sorted(xi2), average(f) <= (1/5) sum_{r=0}^4 f(w_r).
    perms4 = []
    used4 = [False] * 4
    cur4 = [0] * 4

    def bt4(depth: int) -> None:
        if depth == 4:
            perms4.append((cur4[0], cur4[1], cur4[2], cur4[3]))
            return
        for x in range(4):
            if not used4[x]:
                used4[x] = True
                cur4[depth] = x
                bt4(depth + 1)
                used4[x] = False

    bt4(0)
    if len(perms4) != 24:
        fail("Internal 4-permutation enumeration mismatch")

    f_cache = {}

    def eval_bary_f(u):
        if u in f_cache:
            return f_cache[u]
        ws = (kuhn_n - u[3], u[3] - u[2], u[2] - u[1], u[1] - u[0], u[0])
        pt = [sum((ws[r] * vs[r][j] for r in range(5)), Fraction(0, 1)) / kuhn_n for j in range(4)]
        b5 = one - (pt[0] + pt[1] + pt[2] + pt[3])
        if pt[0] <= 0 or pt[1] <= 0 or pt[2] <= 0 or pt[3] <= 0 or b5 <= 0:
            fail("Kuhn sub-simplex vertex outside positive orthant")
        fv = one / (pt[0] * pt[1] * pt[2] * pt[3] * b5)
        f_cache[u] = fv
        return fv

    sub_count = 0
    tot_f = Fraction(0, 1)
    for c0 in range(kuhn_n):
        for c1 in range(c0, kuhn_n):
            for c2 in range(c1, kuhn_n):
                for c3 in range(c2, kuhn_n):
                    for pi in perms4:
                        cur_u = [c0, c1, c2, c3]
                        verts = [(c0, c1, c2, c3)]
                        ok = True
                        for st in pi:
                            cur_u[st] += 1
                            if not (cur_u[0] <= cur_u[1] <= cur_u[2] <= cur_u[3]):
                                ok = False
                                break
                            verts.append((cur_u[0], cur_u[1], cur_u[2], cur_u[3]))
                        if ok:
                            sub_count += 1
                            for vt in verts:
                                tot_f += eval_bary_f(vt)
    if sub_count != kuhn_n ** 4:
        fail("Kuhn 4-simplex subdivision count != kuhn_n^4")
    c1_up = Fraction(total_mult, 5 * sub_count) * vol * tot_f

    centroid = [sum((vs[r][j] for r in range(5)), Fraction(0, 1)) / 5 for j in range(4)]
    bc5 = one - (centroid[0] + centroid[1] + centroid[2] + centroid[3])
    f_cent = one / (centroid[0] * centroid[1] * centroid[2] * centroid[3] * bc5)
    c1_lb = total_mult * vol * f_cent

    if not (0 < c1_lb < c1_up < one):
        fail("Invalid c1 bracket 0 < c1_lb < c1_up < 1")

    # 8. Final certified upper bound C_88b <= 2 / (theta * (1 - c1_up)) < claimed_ub < sota_ub
    c0_up = Fraction(2, 1) / (theta * (one - c1_up))
    if not (c0_up < claimed_ub):
        fail("Certified c0_up >= claimed_ub")
    if not (claimed_ub < sota_ub):
        fail("claimed_ub does not strictly beat sota_ub")

    # 9. Cross-check derived_witness fields for exact consistency
    dw = require_dict(root.get("derived_witness"), "derived_witness")
    if parse_rat(dw.get("theta"), "dw.theta") != theta:
        fail("derived_witness.theta mismatch")
    if parse_rat(dw.get("eta"), "dw.eta") != eta:
        fail("derived_witness.eta mismatch")
    if parse_rat(dw.get("vol_4simplex"), "dw.vol_4simplex") != vol:
        fail("derived_witness.vol_4simplex mismatch")
    if parse_bounded_int(dw.get("kuhn_subsimplex_count"), 1, 4096, "dw.kuhn_subsimplex_count") != sub_count:
        fail("derived_witness.kuhn_subsimplex_count mismatch")
    if parse_rat(dw.get("c1_lower_jensen"), "dw.c1_lower_jensen") != c1_lb:
        fail("derived_witness.c1_lower_jensen mismatch")
    if parse_rat(dw.get("c1_upper_hh"), "dw.c1_upper_hh") != c1_up:
        fail("derived_witness.c1_upper_hh mismatch")
    if parse_rat(dw.get("c0_upper_exact"), "dw.c0_upper_exact") != c0_up:
        fail("derived_witness.c0_upper_exact mismatch")
    if parse_rat(dw.get("strict_improvement_vs_sota"), "dw.gain") != sota_ub - claimed_ub:
        fail("derived_witness.strict_improvement_vs_sota mismatch")
    if parse_bounded_int(dw.get("rho5_permutation_count"), 0, 120, "dw.rho5") != rho5_count:
        fail("derived_witness.rho5_permutation_count mismatch")
    if parse_bounded_int(dw.get("rho6_permutation_count"), 0, 120, "dw.rho6") != rho6_count:
        fail("derived_witness.rho6_permutation_count mismatch")
    if parse_bounded_int(dw.get("total_permutation_multiplicity"), 0, 120, "dw.total") != total_mult:
        fail("derived_witness.total_permutation_multiplicity mismatch")

    return {
        "pt_sha": pt_sha_actual,
        "theta": theta,
        "c1_lb": c1_lb,
        "c1_up": c1_up,
        "c0_up": c0_up,
        "claimed_ub": claimed_ub,
        "sota_ub": sota_ub,
        "gain": sota_ub - claimed_ub,
        "rho5": rho5_count,
        "rho6": rho6_count,
        "mult": total_mult,
    }


def expect_reject(name: str, fn) -> None:
    try:
        fn()
    except VerificationError:
        return
    fail(f"Negative control {name} FAILED TO REJECT")


def run_negative_controls(base_cert: dict) -> int:
    # NC-01..NC-08: Strict parser exploits
    expect_reject("NC-01_float_literal", lambda: strict_json_loads('{"x": 3.8072}'))
    expect_reject("NC-02_sci_notation", lambda: strict_json_loads('{"x": 1E9}'))
    expect_reject("NC-03_nan_token", lambda: strict_json_loads('{"x": NaN}'))
    expect_reject("NC-04_nested_dup_key", lambda: strict_json_loads('{"a": {"k": 1, "k": 2}}'))
    expect_reject("NC-05_invalid_unicode", lambda: strict_json_loads('{"s": "\\uZZZZ"}'))
    expect_reject("NC-06_lone_surrogate", lambda: strict_json_loads('{"s": "\\uD800"}'))
    expect_reject("NC-07_non_ascii_digit", lambda: parse_rat("\u0661/2", "nc07"))
    expect_reject("NC-08_superscript_digit", lambda: parse_rat("\u00b2/3", "nc08"))

    # NC-09: Raw int where rational string required
    c = copy.deepcopy(base_cert)
    c["parameters"]["omega"] = 1
    expect_reject("NC-09_raw_int_rat", lambda: verify_cert_obj(c))

    # NC-10: Bool where integer required
    c = copy.deepcopy(base_cert)
    c["derived_witness"]["rho5_permutation_count"] = True
    expect_reject("NC-10_bool_int", lambda: verify_cert_obj(c))

    # NC-11: Forged published_theorems coefficient (SHA-256 pin mismatch)
    c = copy.deepcopy(base_cert)
    c["published_theorems"]["Sta25_Prop1_c_omega_coeff"] = "63/1"
    expect_reject("NC-11_forged_theorem_pin", lambda: verify_cert_obj(c))

    # NC-12: Push omega past 1/79 barrier (breaks Type III / xi2 < xi3)
    c = copy.deepcopy(base_cert)
    c["parameters"]["omega"] = "1/78"
    expect_reject("NC-12_omega_past_barrier", lambda: verify_cert_obj(c))

    # NC-13: Violate Type I [BI17] Lemma 1 by shrinking xi1
    c = copy.deepcopy(base_cert)
    c["parameters"]["xi1"] = "1/3"
    expect_reject("NC-13_typeI_violation", lambda: verify_cert_obj(c))

    # NC-14: Violate xi2 + delta < xi3
    c = copy.deepcopy(base_cert)
    c["parameters"]["xi3"] = c["parameters"]["xi2"]
    expect_reject("NC-14_xi2_ge_xi3", lambda: verify_cert_obj(c))

    # NC-15: Perturb simplex vertex off facet
    c = copy.deepcopy(base_cert)
    c["simplex_vertices_r4"][0][0] = "200001/1000000"
    expect_reject("NC-15_perturbed_vertex", lambda: verify_cert_obj(c))

    # NC-16: Claim impossible UB below exact c0_up
    c = copy.deepcopy(base_cert)
    c["parameters"]["claimed_ub"] = "3807235/1000000"
    expect_reject("NC-16_unjustified_ub", lambda: verify_cert_obj(c))

    # NC-17: Claim UB not beating SOTA
    c = copy.deepcopy(base_cert)
    c["parameters"]["claimed_ub"] = "38075/10000"
    expect_reject("NC-17_no_sota_gain", lambda: verify_cert_obj(c))

    # NC-18: Out-of-bounds integer narrowing attack
    c = copy.deepcopy(base_cert)
    c["derived_witness"]["rho5_permutation_count"] = 10**40
    expect_reject("NC-18_huge_int_bounds", lambda: verify_cert_obj(c))

    # NC-19: Surgical [Sta25] Lemma 20 exploit (xi1 = 7/20 => 4*zeta = 0.9797 < 1)
    c = copy.deepcopy(base_cert)
    c["parameters"]["xi1"] = "7/20"
    expect_reject("NC-19_4zeta_le_1", lambda: verify_cert_obj(c))

    return 19


def main() -> int:
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else (Path(__file__).resolve().parent / "c88b_ub_cert.json")
    try:
        raw_bytes = cert_path.read_bytes()
        cert_sha = hashlib.sha256(raw_bytes).hexdigest()
        raw_text = raw_bytes.decode("utf-8")
        cert = strict_json_loads(raw_text)
        res = verify_cert_obj(cert)
        nc_passed = run_negative_controls(cert)
    except (VerificationError, UnicodeDecodeError, OSError) as exc:
        print(f"REJECTED: {exc}")
        return 1

    print("C_88b UB INDEPENDENT VERIFICATION")
    print(f"CERT_SHA256: {cert_sha}")
    print(f"THEOREMS_PIN_SHA256: {res['pt_sha']}")
    print("UNCONDITIONAL: true")
    print(f"PERMUTATIONS: rho5={res['rho5']} rho6={res['rho6']} total={res['mult']}")
    print(f"THETA_DEC12: {format_decimal_trunc(res['theta'], 12)}")
    print(f"C1_LB_DEC12: {format_decimal_trunc(res['c1_lb'], 12)}")
    print(f"C1_UB_DEC12: {format_decimal_trunc(res['c1_up'], 12)}")
    print(f"C0_UB_DEC12: {format_decimal_trunc(res['c0_up'], 12)}")
    print(f"CLAIMED_UB: {res['claimed_ub'].numerator}/{res['claimed_ub'].denominator}")
    print(f"SOTA_UB: {res['sota_ub'].numerator}/{res['sota_ub'].denominator}")
    print(f"STRICT_GAIN: {res['gain'].numerator}/{res['gain'].denominator}")
    print(f"NEGATIVE_CONTROLS: {nc_passed}/{nc_passed} REJECTED")
    print("VERDICT: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
