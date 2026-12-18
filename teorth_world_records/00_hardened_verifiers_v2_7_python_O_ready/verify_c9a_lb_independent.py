#!/usr/bin/env python3
"""Independent zero-float verifier (Engine 1: pure Python 3 stdlib) for WR #83 (C_9a LB).

Certifies C_9a = Theta(C_7) > 3258849408999999/1000000000000000 = 3.258849408999999
  > 1629424703634283069/500000000000000000 = 3.258849407268566138 (PR #1101)
  > 3258849407268554/1000000000000000 = 3.258849407268554 (PR #1088)
  > 3258840854198368095938177042064/10^30 ([AH2026C7b], live main),

100% UNCONDITIONAL self-contained combinatorial verification from first principles:
  1. Verifies all 218 five-coordinate factors are strict independent sets in C_7^{box 5}
     (including 1 brand-new synthesized 5D factor) and verifies all 22 base edges,
  2. Builds and verifies the 10-coordinate exchanged side code (all fibers independent,
     zero cross-fiber conflicts across all adjacent 5D base points),
  3. Verifies exact pairwise separation across all 7 upgraded side books (w = 3..9,
     1,039 parity-weighted side-book upgrades) and computes exact (P, Q) masses,
  4. Verifies all physical batch frames (base edges, flip symmetry, RULE and WORDS
     separations) and all 300-coordinate marked terminal rectangles and block separations,
  5. Verifies the exact 10^45-floored rational Filling Lemma anchor-supply, target-batch,
     and strictly positive unmarked-target surplus inequalities.

Zero floats, zero external packages, zero assert statements.
"""
from collections import Counter, defaultdict
import copy
from fractions import Fraction
import hashlib
from itertools import product
from math import isqrt, prod
from pathlib import Path
import sys

MAX_JSON_DEPTH = 128
MAX_INT_DIGITS = 2000
MAX_RAT_LEN = 4096

PINNED_SOTA_SHA256 = "46783fb962c7350ab73e4034e28c1f609ca2c32590bd212f116658774e350091"

LABELS = "BNADOHV"
BASE_EDGES = tuple(
    xy
    for edge in "BO BH BV NA ND NO NH NV AD AH DV".split()
    for xy in (edge, edge[::-1])
)
STRIDES = (1, 7, 49, 343, 2401)
LIMIT = 7**5
UNIVERSE = (1 << LIMIT) - 1
LOW = {s: UNIVERSE // ((1 << (7 * s)) - 1) * ((1 << s) - 1) for s in STRIDES}

FLIP_NODE = dict(zip(LABELS + "XY", "BNDAOVHYX"))
FIXED_RULES = {"B": "BB HD VA DV AH", "O": "ON NO", "H": "HN NV", "V": "VN NH"}
SLOT_WIDTHS = (35, 65, 50)

FRAME_LETTERS = "BNADHVZWFXY"
FRAME_FLIP = "BNDAVHWZFYX"
FRAME_INDICES = (0, 1, 2, 3, 5, 6, 7, 1, 7)
FRAME_EDGES = {
    uv
    for pair in "BH BV NA ND NH NV AD AH DV ZA ZD ZH WA WD WV FA FD XA XV YD YH".split()
    for uv in (pair, pair[::-1])
}
FRAME_RULE = {
    "B": "BB HD VA DV AH",
    "A": "AF FD",
    "D": "DF FA",
    "H": "HW WV",
    "V": "VZ ZH",
    "N": "NN AA AD DA DD",
    "Z": "ZW AA AD DA DD",
    "W": "WZ AA AD DA DD",
    "F": "FF AA AD DA DD",
    "X": "XZ AD DD *A",
    "Y": "YW AA DA *D",
}
FRAME_WORDS = {
    2: "BB HD VA DV AH HN NV".split(),
    3: "AHB AZH BAV BBB BDH HXX VAX VBA VHV XHA XVX XZV".split(),
    4: (
        "AHBB AVVA AXBH AXHX BABH BAHX BBBB BBHA DVBB DVHA HAAV HADH HVVX HXDB HXNX "
        "NVAB NVNA VADB VANX VBAB VBZA VVNV VXHV XXDH XXVX XXYV ZHDB ZHNX ZVVV"
    ).split(),
}
GRID = 10**45
WIDTHS_1_9 = (1, 2, 3, 4, 5, 6, 7, 8, 9)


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


def format_decimal_trunc(r: Fraction, digits: int) -> str:
    neg = r < 0
    ar = -r if neg else r
    scale = 10**digits
    scaled = (ar.numerator * scale) // ar.denominator
    ip = scaled // scale
    fp = scaled % scale
    return f"{'-' if neg else ''}{ip}.{fp:0{digits}d}"


# ---------------------------------------------------------------------------
# Combinatorial C_7^{box 5}, 10D fiber, side-book, frame, rectangle, anchor checks
# ---------------------------------------------------------------------------
def plus_bits(bits: int, step: int) -> int:
    end = LOW[step] << (6 * step)
    return ((bits & end) >> (6 * step)) | ((bits & ~end) << step)


def closed_bits(bits: int) -> int:
    for s in STRIDES:
        start = LOW[s]
        minus = ((bits & start) << (6 * s)) | ((bits & ~start) >> s)
        bits |= plus_bits(bits, s) | minus
    return bits


def check_independent_5d(points, label: str) -> int:
    require(isinstance(points, list), f"{label}: expected point list")
    bits = 0
    for x in points:
        xi = parse_bounded_int(x, 0, LIMIT - 1, label + ".pt")
        require(not ((bits >> xi) & 1), f"{label}: repeated 5D point")
        bits |= 1 << xi
    box = bits
    for s in STRIDES:
        other = plus_bits(box, s)
        require(not (box & other), f"{label}: overlapping binary cubes in C_7^5")
        box |= other
    return bits


def transform_5d(x: int, width: int) -> int:
    a = x % 7
    b = (x // 7) % 7
    c = (x // 49) % 7
    d = (x // 343) % 7
    e = (x // 2401) % 7
    if width == 2:
        y0, y1, y2, y3, y4 = (2 - b) % 7, d, a, (2 - c) % 7, e
    else:
        y0, y1, y2, y3, y4 = a, (2 - c) % 7, e, b, (2 - d) % 7
    return y0 + 7 * y1 + 49 * y2 + 343 * y3 + 2401 * y4


def make_conflict_index(rows, separates):
    require(len(rows) > 0, "empty row family")
    w = len(rows[0])
    columns = []
    for j in range(w):
        classes = defaultdict(int)
        for i, row in enumerate(rows):
            require(len(row) == w, "inconsistent row width")
            classes[row[j]] |= 1 << i
        columns.append(classes)
    at_cache = {}

    def at(j: int, x):
        key = (j, x)
        if key not in at_cache:
            m = 0
            for y, mask in columns[j].items():
                if not separates(x, y):
                    m |= mask
            at_cache[key] = m
        return at_cache[key]

    full_mask = (1 << len(rows)) - 1

    def matches(row):
        require(len(row) == w, "rectangle width mismatch")
        bits = full_mask
        for j, x in enumerate(row):
            bits &= at(j, x)
            if bits == 0:
                return 0
        return bits

    return matches


def check_separated_rows(rows, separates, label: str) -> None:
    matches = make_conflict_index(rows, separates)
    for i, row in enumerate(rows):
        if matches(row) != (1 << i):
            fail(f"{label}: separation conflict in row {i}")


def parity_profile(points, even_bits: int, odd_bits: int):
    h0 = h1 = h2 = h3 = 0
    for p in points:
        x = transform_5d(p, 3)
        c = ((even_bits >> x) & 1) + 2 * ((odd_bits >> x) & 1)
        if c == 0:
            h0 += 1
        elif c == 1:
            h1 += 1
        elif c == 2:
            h2 += 1
        else:
            h3 += 1
    n = len(points)
    return (n, n - h0, h1 + h2, h1 - h2)


class Counting:
    def __init__(self, q: int, d: int) -> None:
        self.q = q
        self.d = d
        self.free_cache = {}
        self.d_cache = {}

    def free(self, width: int) -> int:
        if width not in self.free_cache:
            self.free_cache[width] = self.q**width
        return self.free_cache[width]

    def pow_d(self, fixed: int) -> int:
        if fixed not in self.d_cache:
            self.d_cache[fixed] = self.d**fixed
        return self.d_cache[fixed]

    def count(self, size: int, fixed: int, free_w: int = 0) -> int:
        return size * self.pow_d(fixed) * self.free(free_w)


def verify_base_and_10d(seed, exchanges, count: Counting):
    ph = get_req(seed, "PH", "bpz_seed")
    pv = get_req(seed, "PV", "bpz_seed")
    i0 = get_req(seed, "I0", "bpz_seed")
    x_list = get_req(seed, "X", "bpz_seed")
    priv = get_req(seed, "private_pairs", "bpz_seed")
    require(isinstance(i0, list) and isinstance(x_list, list) and isinstance(priv, list), "bpz_seed lists")

    h_bits = check_independent_5d(ph, "bpz.PH")
    v_bits = check_independent_5d(pv, "bpz.PV")
    h_ball = closed_bits(h_bits)
    v_ball = closed_bits(v_bits)

    o_list = []
    for pair in priv:
        require(isinstance(pair, list) and len(pair) == 2, "bpz.private_pairs item")
        o_list.append(parse_bounded_int(pair[0], 0, LIMIT - 1, "bpz.private_pairs.0"))
        parse_bounded_int(pair[1], 0, LIMIT - 1, "bpz.private_pairs.1")
    i0_ints = [parse_bounded_int(p, 0, LIMIT - 1, "bpz.I0") for p in i0]
    x_ints = [parse_bounded_int(p, 0, LIMIT - 1, "bpz.X") for p in x_list]

    b_list = sorted(set(i0_ints) - set(o_list))
    a_list = [p for p in x_ints if (v_ball >> p) & 1]
    d_list = [p for p in x_ints if (h_ball >> p) & 1]
    n_list = sorted(set(x_ints) - set(a_list) - set(d_list))
    h_ints = [parse_bounded_int(p, 0, LIMIT - 1, "bpz.PH") for p in ph]
    v_ints = [parse_bounded_int(p, 0, LIMIT - 1, "bpz.PV") for p in pv]

    factors = {"B": b_list, "N": n_list, "A": a_list, "D": d_list, "O": o_list, "H": h_ints, "V": v_ints}
    sets = {k: check_independent_5d(f, f"base.{k}") for k, f in factors.items()}
    closed_map = {k: closed_bits(b) for k, b in sets.items()}
    for u, v in BASE_EDGES:
        require(not (closed_map[u] & sets[v]), f"base edge conflict {u}{v}")

    even_bits = closed_map["N"]
    odd_bits = closed_bits(sets["A"] | sets["D"])

    # Build and verify 10D exchanged side code
    images = {k: [transform_5d(p, 2) for p in f] for k, f in factors.items()}
    fibers = defaultdict(set)
    for pair_str in "BB HD VA DV AH ON NO".split():
        a_c, b_c = pair_str[0], pair_str[1]
        for x in images[a_c]:
            fibers[x].update(images[b_c])
    require(isinstance(exchanges, list), "exchanges must be list")
    for idx_e, item in enumerate(exchanges):
        require(isinstance(item, list) and len(item) == 3, f"exchange[{idx_e}] shape")
        sg = item[0]
        require(sg in ("+", "-"), f"exchange[{idx_e}] sign")
        ex_x = parse_bounded_int(item[1], 0, LIMIT - 1, f"exchange[{idx_e}].x")
        ex_y = parse_bounded_int(item[2], 0, LIMIT - 1, f"exchange[{idx_e}].y")
        if sg == "+":
            fibers[ex_x].add(ex_y)
        else:
            require(ex_y in fibers[ex_x], f"exchange[{idx_e}] remove missing point")
            fibers[ex_x].remove(ex_y)

    fiber_sets = {}
    support_bits = 0
    for x, fset in fibers.items():
        if fset:
            fb = check_independent_5d(sorted(fset), f"fiber10[{x}]")
            fiber_sets[x] = fb
            support_bits |= 1 << x

    j2 = q2 = 0
    for x, fb in fiber_sets.items():
        neighbors = closed_bits(1 << x) & support_bits & ((1 << x) - 1)
        banned = closed_bits(fb)
        while neighbors:
            top = neighbors.bit_length() - 1
            require(not (banned & fiber_sets[top]), f"10D fiber conflict ({x},{top})")
            neighbors ^= 1 << top
        hits = (even_bits if ((even_bits >> x) & 1) else 0) | (odd_bits if ((odd_bits >> x) & 1) else 0)
        j2 += fb.bit_count()
        q2 += (fb & ~hits).bit_count()

    seed_sizes = {k: count.count(len(v), 5) for k, v in factors.items()}
    side_2 = (count.count(j2 - q2, 10), count.count(q2, 10))
    return factors, even_bits, odd_bits, seed_sizes, side_2, j2, q2


def verify_side_books(factors, even_bits, odd_bits, cert_factors, diff_factors, side_books, count: Counting):
    z = sorted((set(factors["N"]) - {4092, 15643}) | {6494, 15685})
    library = [factors[c] for c in LABELS] + [z]

    require(isinstance(cert_factors, list), "cert_factors must be list")
    for idx_f, f_pts in enumerate(cert_factors):
        require(isinstance(f_pts, list), f"cert_factors[{idx_f}] must be list")
        library.append([parse_bounded_int(p, 0, LIMIT - 1, f"cert_factors[{idx_f}]") for p in f_pts])

    require(isinstance(diff_factors, list), "diff_factors must be list")
    for idx_d, entry in enumerate(diff_factors):
        require(isinstance(entry, list) and len(entry) >= 1, f"diff_factors[{idx_d}] empty")
        parent = parse_bounded_int(entry[0], -1, len(library) - 1, f"diff_factors[{idx_d}].parent")
        start = set() if parent == -1 else set(library[parent])
        toggles = [parse_bounded_int(t, 0, LIMIT - 1, f"diff_factors[{idx_d}].t") for t in entry[1:]]
        library.append(sorted(start.symmetric_difference(toggles)))

    n_lib = len(library)
    sets = [check_independent_5d(pts, f"lib[{i}]") for i, pts in enumerate(library)]
    balls = [closed_bits(b) for b in sets]
    table = [[not (balls[i] & sets[j]) for j in range(n_lib)] for i in range(n_lib)]
    profiles = [parity_profile(pts, even_bits, odd_bits) for pts in library]
    wildcard = n_lib
    profiles.append((1, 1, 0, 0))

    def sep_5d(x: int, y: int) -> bool:
        return x != wildcard and y != wildcard and table[x][y]

    require(isinstance(side_books, dict), "side_books must be object")
    sides = {}
    book_counts = {}
    for w in range(3, 10):
        raw_rows = get_req(side_books, str(w), "side_books")
        require(isinstance(raw_rows, list) and len(raw_rows) > 0, f"side_books[{w}] nonempty list")
        rows = []
        for r_i, row in enumerate(raw_rows):
            require(isinstance(row, list) and len(row) == w, f"side_books[{w}][{r_i}] length")
            t = tuple(parse_bounded_int(a, 0, wildcard, f"side_books[{w}][{r_i}]") for a in row)
            rows.append(t)
        check_separated_rows(rows, sep_5d, f"side_books[{w}]")
        p_mass = q_mass = 0
        for row in rows:
            tot = non = sing = sgn = 1
            wc = 0
            for a in row:
                if a == wildcard:
                    wc += 1
                else:
                    p0, p1, p2, p3 = profiles[a]
                    tot *= p0
                    non *= p1
                    sing *= p2
                    sgn *= p3
            q = tot - non + (sing - sgn) // 2
            fixed = 5 * (w - wc)
            p_mass += count.count(tot - q, fixed, 5 * w - fixed)
            q_mass += count.count(q, fixed, 5 * w - fixed)
        sides[w] = (p_mass, q_mass)
        book_counts[w] = len(rows)

    base_table = [row[:8] for row in table[:8]]
    base_profiles = profiles[:8]
    return n_lib, sides, book_counts, (base_table, base_profiles)


def verify_batch_frames(base_data, count: Counting, needed_batches):
    table, profiles = base_data
    idx_map = {a: [i] for a, i in zip(FRAME_LETTERS[:-2], FRAME_INDICES)}
    idx_map["X"] = idx_map["W"] + idx_map["D"]
    idx_map["Y"] = idx_map["Z"] + idx_map["A"]
    for a, seq in idx_map.items():
        check_separated_rows([(i,) for i in seq], lambda i, j: table[i][j], f"frame_idx.{a}")
    flip_map = dict(zip(FRAME_LETTERS, FRAME_FLIP))
    for uv in FRAME_EDGES:
        a, b = uv[0], uv[1]
        for i in idx_map[a]:
            for j in idx_map[b]:
                require(table[i][j], f"frame base edge {a}{b}")
        require(flip_map[a] + flip_map[b] in FRAME_EDGES, f"frame flip edge {a}{b}")

    def check_word_set(words_list, n_len: int, lbl: str):
        for w in words_list:
            require(len(w) == n_len, f"{lbl} width")
        check_separated_rows([tuple(w) for w in words_list], lambda x, y: (x + y) in FRAME_EDGES, lbl)

    for a, rw in FRAME_RULE.items():
        check_word_set(rw.split(), 2, f"frame_rule.{a}")
    for uv in FRAME_EDGES:
        a, b = uv[0], uv[1]
        check_word_set(FRAME_RULE[a].split() + FRAME_RULE[b].split(), 2, f"frame_rule_edge.{a}{b}")
    for n_len, words_list in FRAME_WORDS.items():
        check_word_set(words_list, n_len, f"frame_words.{n_len}")

    def frame_base(i: int):
        total, nonempty, singleton, signed = profiles[i]
        require(total == nonempty, "empty base parity mark")
        return (count.count(total, 5), count.count(singleton, 5), count.count(signed, 5))

    def join_frame(left, right):
        k, l = left[0], right[0]
        left_d = dict(left[1])
        left_d["*"] = (count.free(5 * k), 0, 0)
        res = {}
        for a, rw in FRAME_RULE.items():
            t0 = t1 = t2 = 0
            for pair in rw.split():
                x_c, y_c = pair[0], pair[1]
                lx, ry = left_d[x_c], right[1][y_c]
                t0 += lx[0] * ry[0]
                t1 += lx[1] * ry[1]
                t2 += lx[2] * ry[2]
            res[a] = (t0, t1, t2)
        return (k + l, res)

    base_f = {a: frame_base(i) for a, i in zip(FRAME_LETTERS[:-2], FRAME_INDICES)}
    base_f["X"] = tuple(base_f["W"][j] + base_f["D"][j] for j in range(3))
    base_f["Y"] = tuple(base_f["Z"][j] + base_f["A"][j] for j in range(3))
    ta = (1, base_f)
    tb = (1, {a: base_f[flip_map[a]] for a in FRAME_LETTERS})
    trees = [ta]
    for _ in range(2, 8):
        trees.append(join_frame(trees[-1], tb))
    ba = join_frame(tb, ta)
    trees.append(join_frame(trees[5], ba))
    trees.append(join_frame(trees[5], join_frame(ba, ta)))
    frames = dict(trees)

    tables = {}
    for batch in needed_batches:
        m = len(batch)
        require(m in FRAME_WORDS, "invalid batch length")
        for k in batch:
            require(k in frames, "invalid batch width")
        bins = [0] * (1 << m)
        for word in FRAME_WORDS[m]:
            terms = [1]
            for k, c in zip(batch, word):
                total, single, signed = frames[k][c]
                q = (single - signed) // 2
                p = total - q
                terms = [x * p for x in terms] + [x * q for x in terms]
            for idx_b in range(1 << m):
                bins[idx_b] += terms[idx_b]
        tables[batch] = bins
    return tables


class NodeInfo:
    __slots__ = ("width", "weights", "frame", "ordinary", "source")

    def __init__(self, width: int, weights: dict, frame: tuple, ordinary: bool, source: tuple):
        self.width = width
        self.weights = weights
        self.frame = frame
        self.ordinary = ordinary
        self.source = source


def side_weights_of_node(node: NodeInfo, mode: str, sides: dict, count: Counting):
    if mode == "zero":
        return (count.free(node.width), 0)
    if mode == "own":
        x = node.weights
        return (x["N"], x["A"] + x["D"])
    require(mode == "flat" and node.ordinary, "side code requires ordinary left")
    return sides[node.width // 5]


def assemble_nodes(instructions, seed_sizes: dict, sides: dict, count: Counting):
    require(isinstance(instructions, list) and len(instructions) > 0, "layout.nodes list")
    nodes = []
    for idx_n, ins in enumerate(instructions):
        require(isinstance(ins, list) and len(ins) >= 1, f"node[{idx_n}] format")
        op = ins[0]
        if op == "b":
            require(len(ins) == 1, f"node[{idx_n}] b arity")
            w = dict(seed_sizes)
            w["X"] = seed_sizes["N"] + seed_sizes["D"]
            w["Y"] = seed_sizes["N"] + seed_sizes["A"]
            nodes.append(NodeInfo(5, w, (), True, ()))
        elif op == "f":
            require(len(ins) == 2, f"node[{idx_n}] f arity")
            src = parse_bounded_int(ins[1], 0, len(nodes) - 1, f"node[{idx_n}].src")
            u = nodes[src]
            w = {a: u.weights[FLIP_NODE[a]] for a in FLIP_NODE}
            nodes.append(NodeInfo(u.width, w, ("f", u.frame), u.ordinary, (src,)))
        elif op in ("p", "h"):
            if op == "p":
                require(len(ins) == 3, f"node[{idx_n}] p arity")
                l_i = parse_bounded_int(ins[1], 0, len(nodes) - 1, f"node[{idx_n}].l")
                r_i = parse_bounded_int(ins[2], 0, len(nodes) - 1, f"node[{idx_n}].r")
                s_i, h_m, v_m = l_i, "own", "own"
            else:
                require(len(ins) == 6, f"node[{idx_n}] h arity")
                l_i = parse_bounded_int(ins[1], 0, len(nodes) - 1, f"node[{idx_n}].l")
                r_i = parse_bounded_int(ins[2], 0, len(nodes) - 1, f"node[{idx_n}].r")
                s_i = parse_bounded_int(ins[3], 0, len(nodes) - 1, f"node[{idx_n}].s")
                h_m, v_m = ins[4], ins[5]
                require(h_m in ("zero", "flat", "own") and v_m in ("zero", "flat", "own"), f"node[{idx_n}] mode")
            left_n, right_n, src_n = nodes[l_i], nodes[r_i], nodes[s_i]
            require(src_n.frame == left_n.frame and src_n.width == left_n.width, f"node[{idx_n}] source frame")
            x, y, z = left_n.weights, right_n.weights, src_n.weights
            ph, qh = side_weights_of_node(left_n, h_m, sides, count)
            pv, qv = side_weights_of_node(left_n, v_m, sides, count)
            w = {}
            for a, words in FIXED_RULES.items():
                w[a] = sum(x[p[0]] * y[p[1]] for p in words.split())
            w["N"] = z["N"] * y["N"] + qh * y["D"] + qv * y["A"]
            w["A"] = z["A"] * y["N"] + ph * y["D"]
            w["D"] = z["D"] * y["N"] + pv * y["A"]
            w["X"] = z["X"] * y["N"] + qh * y["D"] + count.free(left_n.width) * y["A"]
            w["Y"] = z["Y"] * y["N"] + count.free(left_n.width) * y["D"] + qv * y["A"]
            ordinary = (op == "p") and left_n.ordinary and right_n.ordinary
            nodes.append(NodeInfo(left_n.width + right_n.width, w, (l_i, r_i), ordinary, (s_i, h_m, v_m)))
        else:
            fail(f"node[{idx_n}] unknown instruction")
    return nodes


def verify_rectangles(seed_sizes: dict, sides: dict, layout: dict, count: Counting, subcodes: dict):
    nodes = assemble_nodes(get_req(layout, "nodes", "layout"), seed_sizes, sides, count)
    mode_order = {"zero": 0, "flat": 1, "own": 2}
    base_edge_set = set(BASE_EDGES)
    cmp_cache = {}

    def compare(i: int, a: str, j: int, b: str) -> bool:
        key = (i, a, j, b)
        if key in cmp_cache:
            return cmp_cache[key]
        if a == "X":
            res = (b in "AV") and compare(i, "N", j, b)
        elif a == "Y":
            res = (b in "DH") and compare(i, "N", j, b)
        elif b == "X":
            res = (a in "AV") and compare(i, a, j, "N")
        elif b == "Y":
            res = (a in "DH") and compare(i, a, j, "N")
        else:
            u, v = nodes[i], nodes[j]
            if (a + b) not in base_edge_set or u.frame != v.frame:
                res = False
            elif i == j or a in FIXED_RULES or b in FIXED_RULES:
                res = True
            elif u.frame[0] == "f":
                res = compare(u.source[0], FLIP_NODE[a], v.source[0], FLIP_NODE[b])
            elif b == "N":
                res = compare(j, b, i, a)
            else:
                s_i, h_m, k_m = u.source
                t_i, g_m, m_m = v.source
                if a == "N" and (mode_order[h_m] > mode_order[g_m] if b == "A" else mode_order[k_m] > mode_order[m_m]):
                    res = False
                else:
                    res = compare(s_i, a, t_i, b)
        cmp_cache[key] = res
        return res

    layer_cache = {}

    def layers(i: int, a: str):
        key = (i, a)
        if key in layer_cache:
            return layer_cache[key]
        node = nodes[i]
        if not node.frame:
            even_t = (((i, "N"),),)
            odd_t = (((i, a),),)
            res = ((even_t, odd_t, even_t + odd_t),)
        elif node.frame[0] == "f":
            res = layers(node.source[0], FLIP_NODE[a])
        else:
            l_i, r_i = node.frame
            s_i, h_m, v_m = node.source
            first_m, second_m = (h_m, v_m) if a == "D" else (v_m, h_m)

            def cut(kind: str, mode: str, letter: str):
                if kind == "Q" and mode == "zero":
                    return ()
                return (((l_i, kind, mode), (r_i, letter)),)

            out = [
                tuple(tuple(p + ((r_i, "N"),) for p in part) for part in layer)
                for layer in layers(s_i, a)
            ]
            x0, y0, z0 = out[0]
            extra = cut("Q", first_m, a)
            out[0] = (x0 + extra, y0, z0 + extra)
            out.append((cut("Q", second_m, FLIP_NODE[a]), cut("P", second_m, FLIP_NODE[a]), cut("P", "zero", FLIP_NODE[a])))
            res = tuple(out)
        layer_cache[key] = res
        return res

    mass_cache = {}

    def piece_mass(factors_t: tuple, marked: bool = False) -> int:
        key = (factors_t, marked)
        if key in mass_cache:
            return mass_cache[key]
        val = 1
        for unit in factors_t:
            if len(unit) == 2:
                i, a = unit
                val *= count.free(SLOT_WIDTHS[-1 - i]) if i < 0 else nodes[i].weights[a]
            elif not marked:
                l_i, kind, mode = unit
                val *= side_weights_of_node(nodes[l_i], mode, sides, count)[1 if kind == "Q" else 0]
        mass_cache[key] = val
        return val

    parts_cache = {}

    def parts(j: int, token: tuple):
        key = (j, token)
        if key in parts_cache:
            return parts_cache[key]
        i, a = token
        if i == -1:
            require(a == "B", "invalid free slot")
            res = ((token, ((-1 - j, "B"),), 0),)
        else:
            require(0 <= i < len(nodes) and nodes[i].width == SLOT_WIDTHS[j] and a in FLIP_NODE, "invalid token")
            if a in FIXED_RULES:
                res = ((token, (token,), 0),)
            else:
                letter = "A" if a in "AY" else "D"
                col = 0 if a == "N" else (1 if a in "AD" else 2)
                res = tuple((token, p, 0) for layer in layers(i, letter) for p in layer[col])
                require(sum(piece_mass(x[1], False) for x in res) == nodes[i].weights[a], "token mass mismatch")
        parts_cache[key] = res
        return res

    def expand_cell(cell):
        require(isinstance(cell, list) and len(cell) in (1, 2), "cell length")
        parsed_cell = []
        for triple in cell:
            require(isinstance(triple, list) and len(triple) == 3, "triple length")
            t_list = []
            for j, tok in enumerate(triple):
                require(isinstance(tok, list) and len(tok) == 2 and isinstance(tok[1], str), "token format")
                ti = parse_bounded_int(tok[0], -1, len(nodes) - 1, "token.idx")
                t_tup = (ti, tok[1])
                parts(j, t_tup)
                t_list.append(t_tup)
            parsed_cell.append(tuple(t_list))
        if len(parsed_cell) == 1:
            return list(product(*(parts(j, t) for j, t in enumerate(parsed_cell[0]))))
        u, v = parsed_cell
        j = 0 if u[0][1] == "X" else 1
        require(
            u[1 - j] == v[1 - j]
            and u[j][1] == v[2][1] == "X"
            and u[2][1] == v[j][1] == "D"
            and u[j][0] == v[j][0]
            and u[2][0] == v[2][0],
            "invalid 2-triple cell shape",
        )
        out = []
        for a_lay, b_lay in product(layers(u[j][0], "D"), layers(v[2][0], "D")):
            x_m, y_m, z_m = (sum(piece_mass(g, False) for g in grp) for grp in a_lay)
            w_m, c_m, d_m = (sum(piece_mass(g, False) for g in grp) for grp in b_lay)
            plan = ((2, 1), (1, 0)) if z_m * c_m + y_m * w_m >= x_m * c_m + y_m * d_m else ((0, 1), (1, 2))
            for l_idx, r_idx in plan:
                for fixed_p, p_f, q_f in product(parts(1 - j, u[1 - j]), a_lay[l_idx], b_lay[r_idx]):
                    row = [fixed_p, fixed_p, None]
                    row[j] = ((u[j][0], "NDX"[l_idx]), p_f, 0)
                    row[2] = ((u[2][0], "NDX"[r_idx]), q_f, 0)
                    out.append(tuple(row))
        return out

    def apply_marks(rows, runs):
        require(isinstance(runs, list), "marks runs list")
        expanded = []
        for run in runs:
            require(isinstance(run, list) and len(run) >= 1, "marks run")
            cnt_r = parse_bounded_int(run[-1], 0, 100000, "marks.count")
            ms = tuple(parse_bounded_int(a, 1, 3, "marks.slot") for a in run[:-1])
            for _ in range(cnt_r):
                expanded.append(ms)
        require(len(expanded) == len(rows), "marks run length mismatch")
        out = []
        for row, ms in zip(rows, expanded):
            require(len(set(ms)) == len(ms) <= 2, "invalid mark slots")
            r_list = list(row)
            for level, a_slot in enumerate(ms, 1):
                tok, facs, _ = r_list[a_slot - 1]
                require(len(facs[0]) == 3, "marked unit must be side")
                l_i, _, mode = facs[0]
                require(mode in ("flat", "own") and 5 <= nodes[l_i].width <= 45 and nodes[l_i].ordinary, "invalid marked side")
                r_list[a_slot - 1] = (tok, facs, level)
            out.append(tuple(r_list))
        return out

    def piece_tags(row):
        n_m = sum(1 for x in row if x[2] > 0)
        res = [None] * n_m
        for j, x in enumerate(row):
            if x[2] > 0:
                l_i, kind, _ = x[1][0]
                res[x[2] - 1] = (j, nodes[l_i].width // 5, kind)
        return tuple(res)

    def conditional_sep(x_tags, y_tags) -> bool:
        for p, q in zip(x_tags, y_tags):
            if p == q:
                continue
            return p[:2] == q[:2]
        return False

    sep_piece_cache = {}

    def sep_piece(x, y) -> bool:
        key = (x, y)
        if key in sep_piece_cache:
            return sep_piece_cache[key]
        (i, a), x_facs, x_m = x
        (j, b), y_facs, y_m = y
        res = False
        if min(i, j) >= 0:
            if (not (x_m or y_m) or a in FIXED_RULES or b in FIXED_RULES) and compare(i, a, j, b):
                res = True
            else:
                for p, q in zip(reversed(x_facs), reversed(y_facs)):
                    if nodes[p[0]].width != nodes[q[0]].width:
                        break
                    if len(p) == 2 and len(q) == 2 and compare(p[0], p[1], q[0], q[1]):
                        res = True
                        break
                    if len(p) == 3 and len(q) == 3 and p[0] == q[0] and p[1] != q[1]:
                        e_m = "marked" if x_m else p[2]
                        f_m = "marked" if y_m else q[2]
                        if p[1] == "P":
                            e_m, f_m = f_m, e_m
                        if (e_m == f_m and f_m != "marked") or f_m == "own":
                            res = True
                            break
        sep_piece_cache[key] = res
        return res

    raw_cells = get_req(layout, "cells", "layout")
    raw_marks = get_req(layout, "marks", "layout")
    raw_blocks = get_req(layout, "blocks", "layout")
    raw_rows = get_req(layout, "rows", "layout")
    require(isinstance(raw_cells, list) and isinstance(raw_marks, list) and len(raw_cells) == len(raw_marks), "cells/marks length")
    require(isinstance(raw_blocks, list) and len(raw_blocks) > 0, "layout.blocks nonempty")

    original = [expand_cell(c) for c in raw_cells]
    marked = [apply_marks(rows, runs) for rows, runs in zip(original, raw_marks)]
    blocks = []
    for b_i, blk in enumerate(raw_blocks):
        require(isinstance(blk, list) and len(blk) > 0, f"blocks[{b_i}]")
        blocks.append([parse_bounded_int(ci, 0, len(original) - 1, f"blocks[{b_i}]") for ci in blk])

    def check_blocks(cell_rows, lbl: str):
        words = []
        ids = []
        sizes = [Counter() for _ in blocks]
        for b_idx, blk in enumerate(blocks):
            for ci in blk:
                for row in cell_rows[ci]:
                    ids.append(b_idx)
                    words.append(row)
                    tgs = piece_tags(row)
                    key = tuple((t[1], t[2]) for t in tgs)
                    sizes[b_idx][key] += prod(piece_mass(x[1], x[2] > 0) for x in row)
        matches = make_conflict_index(words, sep_piece)
        masks = [0] * len(blocks)
        for i, b_idx in enumerate(ids):
            masks[b_idx] |= 1 << i
        labels_list = [piece_tags(w) for w in words]
        edges = [[i != j for j in range(len(blocks))] for i in range(len(blocks))]
        for i, row in enumerate(words):
            bits = matches(row) & ((1 << i) - 1)
            a_b = ids[i]
            for b_b, mask in enumerate(masks):
                if a_b != b_b and not edges[a_b][b_b]:
                    continue
                clash = bits & mask
                while clash:
                    j = clash.bit_length() - 1
                    if not conditional_sep(labels_list[i], labels_list[j]):
                        require(a_b != b_b, f"{lbl}: conflict within block {a_b}")
                        edges[a_b][b_b] = False
                        edges[b_b][a_b] = False
                        break
                    clash ^= 1 << j
        return sizes, edges

    left_blk, left_edges = check_blocks(marked, "left_blocks")
    right_blk, right_edges = check_blocks(original, "right_blocks")

    require(isinstance(raw_rows, list) and len(raw_rows) > 0, "layout.rows nonempty")
    pairs = []
    for idx_p, pair in enumerate(raw_rows):
        require(isinstance(pair, list) and len(pair) == 2, f"rows[{idx_p}] shape")
        p0 = parse_bounded_int(pair[0], 0, len(blocks) - 1, f"rows[{idx_p}].0")
        p1 = parse_bounded_int(pair[1], 0, len(blocks) - 1, f"rows[{idx_p}].1")
        pairs.append((p0, p1))
    edges_pair = (left_edges, right_edges)
    tagged = [((0, p[0]), (1, p[1])) for p in pairs]
    check_separated_rows(tagged, lambda x, y: edges_pair[x[0]][x[1]][y[1]], "terminal_rows_lr")
    check_separated_rows(tagged, lambda x, y: left_edges[x[1]][y[1]], "terminal_rows_ll")

    grouped = Counter()
    for i, j in pairs:
        rj0 = right_blk[j][()]
        for tag, val in left_blk[i].items():
            grouped[tag] += val * rj0

    result = Counter()
    for key, val in grouped.items():
        if len(key) < 2:
            result[key[0] if key else None] += val
    sec_pairs = sorted({(key[0], key[1][0]) for key in grouped if len(key) == 2})
    for s_tag, k_w in sec_pairs:
        p_v = grouped[(s_tag, (k_w, "P"))]
        q_v = grouped[(s_tag, (k_w, "Q"))]
        val = sum(w * (p_v ** (4 - i.bit_count())) * (q_v ** i.bit_count()) for i, w in enumerate(subcodes[k_w]))
        require(val > 0, "empty secondary family")
        result[s_tag] += isqrt(isqrt(val))

    require(result[None] > 0, "missing unmarked anchor coefficient")
    for k in WIDTHS_1_9:
        for role in ("P", "Q"):
            require(result[(k, role)] > 0, f"missing anchor coefficient ({k},{role})")
    return result, left_blk, pairs


def lower_grid(x: Fraction) -> Fraction:
    return Fraction((x.numerator * GRID) // x.denominator, GRID)


class Mass:
    __slots__ = ("value", "counts")

    def __init__(self, value: Fraction = Fraction(0), counts=None):
        self.value = value
        self.counts = counts if counts is not None else (Fraction(0),) * 9

    def add(self, other):
        return Mass(self.value + other.value, tuple(a + b for a, b in zip(self.counts, other.counts)))

    def mul(self, other):
        sv, ov = self.value, other.value
        return Mass(sv * ov, tuple(a * ov + b * sv for a, b in zip(self.counts, other.counts)))

    def quarter(self):
        require(self.value > 0, "empty group of four")
        # floor((GRID^4) / value^3)^(1/4) / GRID
        num_q = (GRID**4) * (self.value.denominator**3)
        den_q = self.value.numerator**3
        factor = Fraction(isqrt(isqrt(num_q // den_q)), GRID)
        require(factor > 0, "empty fourth-root bound")
        return Mass(factor * self.value, tuple(factor * v / 4 for v in self.counts))


def verify_anchors_exact(layout: dict, tables: dict, anchors: dict, blocks: list, row_pairs: list, count: Counting) -> int:
    denom = parse_strict_uint_str(get_req(layout, "denominator", "layout"), "layout.denominator", allow_zero=False)
    raw_prices = get_req(layout, "prices", "layout")
    require(isinstance(raw_prices, list) and len(raw_prices) == 9, "layout.prices length 9")
    gamma = {
        k: Fraction(parse_strict_uint_str(raw_prices[k - 1], f"layout.prices[{k-1}]", allow_zero=False), denom)
        for k in WIDTHS_1_9
    }

    def weight(n: int, length: int) -> Fraction:
        return lower_grid(Fraction(n, count.free(length)))

    c_map = {s: weight(v, 300 - (5 * s[0] if s is not None else 0)) for s, v in anchors.items()}
    require(Fraction(0) < c_map[None] < Fraction(1), "unmarked anchor coefficient out of (0,1)")

    rows_w = {}
    for batch, bins in tables.items():
        lst = []
        tot_len = 5 * sum(batch)
        for mask, n in enumerate(bins):
            types = tuple((k, "PQ"[(mask >> i) & 1]) for i, k in enumerate(batch))
            lst.append((types, weight(n, tot_len)))
        rows_w[batch] = lst

    right_mass = { (k, r): Mass() for k in WIDTHS_1_9 for r in ("P", "Q") }
    probs = {k: Fraction(0) for k in WIDTHS_1_9}
    raw_right = get_req(layout, "right", "layout")
    require(isinstance(raw_right, list) and len(raw_right) > 0, "layout.right nonempty")
    for idx_r, item in enumerate(raw_right):
        require(isinstance(item, list) and len(item) >= 3, f"layout.right[{idx_r}] shape")
        num_r = parse_strict_uint_str(item[0], f"layout.right[{idx_r}].num", allow_zero=False)
        batch = tuple(parse_bounded_int(k, 1, 9, f"layout.right[{idx_r}].b") for k in item[2:])
        j_pos = parse_bounded_int(item[1], 0, len(batch) - 1, f"layout.right[{idx_r}].j")
        chance = Fraction(num_r, denom)
        probs[batch[j_pos]] += chance
        other = batch[:j_pos] + batch[j_pos + 1 :]
        other_cnts = tuple(other.count(k) for k in WIDTHS_1_9)
        for types, w in rows_w[batch]:
            val = chance * w
            for i, t in enumerate(types):
                if i != j_pos:
                    val *= c_map[t] / gamma[t[0]]
            val = lower_grid(val)
            add_m = Mass(val, tuple(val * oc for oc in other_cnts))
            right_mass[types[j_pos]] = right_mass[types[j_pos]].add(add_m)

    for k in WIDTHS_1_9:
        require(probs[k] == Fraction(1), f"right probability sum != 1 for width {k}")

    local_blk = [
        {seq: weight(v, 150 - 5 * sum(k for k, _ in seq)) for seq, v in row.items()}
        for row in blocks
    ]
    totals = []
    for row in local_blk:
        acc = Mass()
        for seq, w in row.items():
            cur = Mass(w)
            for t in seq:
                cur = cur.mul(right_mass[t])
            acc = acc.add(cur)
        totals.append(acc)

    grouped = defaultdict(Mass)
    for i, j in row_pairs:
        tj = totals[j]
        for seq, w in local_blk[i].items():
            grouped[seq] = grouped[seq].add(Mass(w).mul(tj))

    def fill(batch, lookup):
        acc = Mass()
        for types, w in rows_w[batch]:
            cur = Mass(w)
            for t in types:
                cur = cur.mul(lookup(t))
            acc = acc.add(cur)
        return acc

    sec_pairs = sorted({(seq[0], seq[1][0]) for seq in grouped if len(seq) == 2})
    for s_tag, k_w in sec_pairs:
        grp = fill((k_w,) * 4, lambda t, s_=s_tag: grouped[(s_, t)])
        grouped[(s_tag,)] = grouped[(s_tag,)].add(grp.quarter())

    support = {k: Fraction(0) for k in WIDTHS_1_9}
    contributions = []
    raw_left = get_req(layout, "left", "layout")
    require(isinstance(raw_left, list) and len(raw_left) > 0, "layout.left nonempty")
    for idx_l, item in enumerate(raw_left):
        require(isinstance(item, list) and len(item) >= 2, f"layout.left[{idx_l}] shape")
        num_l = parse_strict_uint_str(item[0], f"layout.left[{idx_l}].num", allow_zero=False)
        batch = tuple(parse_bounded_int(k, 1, 9, f"layout.left[{idx_l}].b") for k in item[1:])
        beta = Fraction(num_l, denom)
        for k in batch:
            support[k] += beta
        grp = fill(batch, lambda t: grouped[(t,)])
        contributions.append((beta, grp, batch))

    z = Fraction(1) - sum(support.values(), Fraction(0))
    require(Fraction(0) < z < grouped[()].value, "unmarked target surplus <= 0 or z <= 0")
    for k in WIDTHS_1_9:
        require(support[k] > 0, f"unused first width {k}")
    for _, grp, batch in contributions:
        rhs = Fraction(1)
        for k in batch:
            rhs *= support[k]
        require(grp.value >= rhs, "target batch inequality failed")

    contributions.append((z, grouped[()], ()))
    demand = []
    for k in WIDTHS_1_9:
        dk = Fraction(0)
        for p_b, m_b, _ in contributions:
            dk += p_b * m_b.counts[k - 1] / m_b.value
        demand.append(dk)
    scale = sum(demand, Fraction(0)) / (Fraction(1) - c_map[None])
    for k in WIDTHS_1_9:
        require(Fraction(0) < demand[k - 1] <= scale * gamma[k], f"anchor supply inequality failed for width {k}")

    diff_surp = grouped[()].value - z
    return (diff_surp.numerator * GRID) // diff_surp.denominator


def verify_cert_obj(cert):
    require(isinstance(cert, dict), "root must be JSON object")
    require(get_req(cert, "schema_version", "root") == "c9a_lb_cert_v1", "invalid schema_version")
    require(get_req(cert, "world_record_id", "root") == "WR_83", "invalid world_record_id")
    require(get_req(cert, "constant", "root") == "C_9a", "invalid constant")
    require(get_req(cert, "direction", "root") == "LB", "invalid direction")
    uncond = get_req(cert, "unconditional", "root")
    require(uncond is True, "WR #83 C_9a LB must have unconditional == true")

    sota = get_req(cert, "sota_reference", "root")
    sota_sha = hashlib.sha256(canonical_json_str(sota).encode("utf-8")).hexdigest()
    require(sota_sha == PINNED_SOTA_SHA256, "sota_reference SHA-256 mismatch")

    sota_main = parse_rat(get_req(sota, "live_main_sota_lb", "sota"), "sota.main")
    sota_pr1088 = parse_rat(get_req(sota, "live_pr1088_sota_lb", "sota"), "sota.pr1088")
    sota_pr1101 = parse_rat(get_req(sota, "live_pr1101_sota_lb", "sota"), "sota.pr1101")

    params = get_req(cert, "parameters", "root")
    base_len = parse_bounded_int(get_req(params, "base_length", "parameters"), 300, 300, "parameters.base_length")
    require(2 * sum(SLOT_WIDTHS) == base_len == 300, "base length must equal 300")
    grid_scale = parse_strict_uint_str(get_req(params, "grid_scale", "parameters"), "parameters.grid_scale", allow_zero=False)
    require(grid_scale == GRID, "grid_scale must equal 10^45")

    claimed_lb = parse_rat(get_req(params, "claimed_lb", "parameters"), "parameters.claimed_lb")
    require(claimed_lb > sota_pr1101 > sota_pr1088 > sota_main, "claimed_lb does not strictly beat live main and open PRs")

    dw = get_req(cert, "derived_witness", "root")
    dw_n5d = parse_bounded_int(get_req(dw, "n_5d_factors", "derived_witness"), 1, 10000, "derived_witness.n_5d_factors")
    dw_nex = parse_bounded_int(get_req(dw, "n_exchanges", "derived_witness"), 0, 100000, "derived_witness.n_exchanges")
    exp_surp = parse_strict_uint_str(get_req(dw, "expected_surplus_1e45", "derived_witness"), "derived_witness.expected_surplus_1e45", allow_zero=False)

    count = Counting(claimed_lb.numerator, claimed_lb.denominator)
    seed = get_req(cert, "bpz_seed", "root")
    exchanges = get_req(cert, "exchanges", "root")
    require(len(exchanges) == dw_nex, "n_exchanges witness mismatch")

    factors, even_bits, odd_bits, seed_sizes, side_2, j2, q2 = verify_base_and_10d(seed, exchanges, count)

    n_lib, sides, book_counts, base_data = verify_side_books(
        factors,
        even_bits,
        odd_bits,
        get_req(cert, "cert_factors", "root"),
        get_req(cert, "diff_factors", "root"),
        get_req(cert, "side_books", "root"),
        count,
    )
    require(n_lib == dw_n5d, "n_5d_factors witness mismatch")
    sides[2] = side_2

    dw_bs = get_req(dw, "side_book_sizes", "derived_witness")
    require(isinstance(dw_bs, dict), "derived_witness.side_book_sizes")
    for w in range(3, 10):
        exp_sz = parse_bounded_int(get_req(dw_bs, str(w), "derived_witness.side_book_sizes"), 1, 100000, f"side_book_sizes[{w}]")
        require(book_counts[w] == exp_sz, f"side_book_sizes[{w}] mismatch")

    layout = get_req(cert, "layout", "root")
    needed_batches = set()
    for item in get_req(layout, "left", "layout"):
        require(isinstance(item, list) and len(item) >= 2, "layout.left item")
        needed_batches.add(tuple(parse_bounded_int(k, 1, 9, "layout.left.b") for k in item[1:]))
    for item in get_req(layout, "right", "layout"):
        require(isinstance(item, list) and len(item) >= 3, "layout.right item")
        needed_batches.add(tuple(parse_bounded_int(k, 1, 9, "layout.right.b") for k in item[2:]))
    for k in WIDTHS_1_9:
        needed_batches.add((k,) * 4)

    tables = verify_batch_frames(base_data, count, sorted(needed_batches))
    subcodes = {k: tables[(k,) * 4] for k in WIDTHS_1_9}
    anchors, blocks, row_pairs = verify_rectangles(seed_sizes, sides, layout, count, subcodes)
    surplus = verify_anchors_exact(layout, tables, anchors, blocks, row_pairs, count)
    require(surplus > 0, "surplus must be strictly positive")
    require(surplus == exp_surp, "surplus_1e45 witness mismatch")

    return {
        "sota_sha": sota_sha,
        "n_lib": n_lib,
        "j2": j2,
        "q2": q2,
        "total_side_rows": sum(book_counts.values()),
        "surplus": surplus,
        "claimed_lb": claimed_lb,
        "sota_main": sota_main,
        "sota_pr1101": sota_pr1101,
        "gain_main": claimed_lb - sota_main,
        "gain_pr1101": claimed_lb - sota_pr1101,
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
    expect_reject("NC-01_float_literal", lambda: strict_json_loads('{"x": 3.258849}'))
    expect_reject("NC-02_sci_notation", lambda: strict_json_loads('{"x": 1e-9}'))
    expect_reject("NC-03_nan_token", lambda: strict_json_loads('{"x": NaN}'))
    expect_reject("NC-04_nested_dup_key", lambda: strict_json_loads('{"a": {"k": 1, "k": 2}}'))
    expect_reject("NC-05_invalid_unicode", lambda: strict_json_loads('{"s": "\\uZZZZ"}'))
    expect_reject("NC-06_lone_surrogate", lambda: strict_json_loads('{"s": "\\uD800"}'))
    expect_reject("NC-07_non_ascii_digit", lambda: parse_rat("\u0661/2", "nc07"))
    expect_reject("NC-08_superscript_digit", lambda: parse_rat("\u00b2/3", "nc08"))

    c = copy.deepcopy(base_cert); c["unconditional"] = False
    expect_reject("NC-09_forged_unconditional_false", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["sota_reference"]["live_pr1101_sota_lb"] = "3/1"
    expect_reject("NC-10_forged_sota_pin", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["cert_factors"][0].append((c["cert_factors"][0][0] + 1) % LIMIT)
    expect_reject("NC-11_non_independent_5d_factor", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["exchanges"].append(["+", 0, 0]); c["derived_witness"]["n_exchanges"] += 1
    expect_reject("NC-12_10d_fiber_conflict", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["side_books"]["3"].append(list(c["side_books"]["3"][0])); c["derived_witness"]["side_book_sizes"]["3"] += 1
    expect_reject("NC-13_side_book_conflict", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["side_books"]["3"][0] = [218, 218, 218]
    expect_reject("NC-14_all_wildcard_row_conflict", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["layout"]["right"][0][0] = str(int(c["layout"]["right"][0][0]) + 1)
    expect_reject("NC-15_right_prob_sum_mismatch", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["parameters"]["claimed_lb"] = "3258849410000000/1000000000000000"
    expect_reject("NC-16_inflated_claimed_lb", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["layout"]["left"][0][0] = str(int(c["layout"]["left"][0][0]) + 10**40)
    expect_reject("NC-17_target_batch_violation", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["layout"]["prices"][0] = str(int(c["layout"]["prices"][0]) // 2)
    expect_reject("NC-18_anchor_supply_violation", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["derived_witness"]["expected_surplus_1e45"] = "1"
    expect_reject("NC-19_surplus_witness_mismatch", lambda: verify_cert_obj(c))

    c = copy.deepcopy(base_cert); c["derived_witness"]["n_5d_factors"] = 10**40
    expect_reject("NC-20_huge_int_bounds", lambda: verify_cert_obj(c))

    return 20


def main() -> int:
    cert_path = Path(sys.argv[1]) if len(sys.argv) >= 2 else Path(__file__).resolve().parent / "c9a_lb_cert.json"
    try:
        sha256_self_test()
        raw_bytes = cert_path.read_bytes()
        cert_sha = hashlib.sha256(raw_bytes).hexdigest()
        text = raw_bytes.decode("utf-8")
        cert = strict_json_loads(text)
        res = verify_cert_obj(cert)
        nc_passed = run_negative_controls(cert)

        print("C_9a LB INDEPENDENT VERIFICATION")
        print(f"CERT_SHA256: {cert_sha}")
        print(f"SOTA_PIN_SHA256: {res['sota_sha']}")
        print("UNCONDITIONAL: true")
        print(f"CONSTRUCTION: base_len=300 factors_5d={res['n_lib']} fiber10_j={res['j2']} fiber10_q={res['q2']} side_rows={res['total_side_rows']}")
        print(f"SURPLUS_1E45: {res['surplus']}")
        print(f"CLAIMED_LB: {res['claimed_lb'].numerator}/{res['claimed_lb'].denominator}")
        print(f"CLAIMED_LB_DEC15: {format_decimal_trunc(res['claimed_lb'], 15)}")
        print(f"SOTA_MAIN_LB: {res['sota_main'].numerator}/{res['sota_main'].denominator}")
        print(f"SOTA_PR1101_LB: {res['sota_pr1101'].numerator}/{res['sota_pr1101'].denominator}")
        print(f"GAIN_VS_MAIN: {res['gain_main'].numerator}/{res['gain_main'].denominator}")
        print(f"GAIN_VS_PR1101: {res['gain_pr1101'].numerator}/{res['gain_pr1101'].denominator}")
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
