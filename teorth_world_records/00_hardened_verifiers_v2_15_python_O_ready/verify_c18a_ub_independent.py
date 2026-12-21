#!/usr/bin/env python3
"""Independent zero-float verifier (Engine 1: pure Python 3 stdlib) for WR #85 (C_18a UB).

Certifies Marton's conjecture / PFR covering exponent over F_2^n:
  C_18 <= 99717541/20000000 = 4.98587705  (exact cert 4.985877048047...)
    < 4985886114361/1000000000000 = 4.985886114361 (live PR #1062, margin -9.064e-6)
    < 2492945963/500000000 = 4.985891926           (live PR #1100, margin -1.488e-5)
    < 4986800651/1000000000 = 4.986800651          ([Iqb2026h] live main, margin -9.236e-4).

UNCONDITIONAL = false (imports MIT-licensed [U2026] Lean 4 MartonPFR semantic bridge and
native binary-copy Diagram row semantics; upstream_bridge is canonically SHA-256 pinned
and verified).

All 112 klbranch inner cyclic-bootstrap identities and all 551 klstep exact-rational descent
identities from elementary_start = 16 down to C_18 < 4.98587705 are independently re-verified
from first principles using ONLY exact Python int / Fraction arithmetic.
Zero floats, zero external packages, zero assert statements.
"""
from collections import Counter
import copy
from fractions import Fraction
from functools import lru_cache
import hashlib
from itertools import permutations, product
from pathlib import Path
import re
import sys

MAX_JSON_DEPTH = 128
MAX_INT_DIGITS = 2000
MAX_RAT_LEN = 4096
MAX_BIT_WIDTH = 120

PINNED_SOTA_SHA256 = "595f3d9e5991b7044d62ed9a88fee081fedf171831aa51c5f5ec466b6132fda2"
PINNED_BRIDGE_SHA256 = "b8148e70e66af2a27609717b93e71bd144ef0c853989a9d65ff7b7ee55576581"
ELEMENTARY_START = Fraction(16, 1)

_WS_RE = re.compile(r"[ \t\r\n]*")
_STR_CHUNK_RE = re.compile(r'[^"\\\x00-\x1f]+')
_DIGITS_RE = re.compile(r"[0-9]+")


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


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# Strict Zero-Float RFC-8259 JSON Parser (pure Python stdlib, fast regex slice)
# ---------------------------------------------------------------------------
class StrictJsonParser:
    def __init__(self, text: str) -> None:
        self.s = text
        self.n = len(text)
        self.i = 0

    def skip_ws(self) -> None:
        m = _WS_RE.match(self.s, self.i)
        if m is not None:
            self.i = m.end()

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
        # Fast path: no escape or control char before closing quote
        m0 = _STR_CHUNK_RE.match(self.s, self.i)
        if m0 is not None and m0.end() < self.n and self.s[m0.end()] == '"':
            res = m0.group(0)
            self.i = m0.end() + 1
            return res
        out = []
        if m0 is not None:
            out.append(m0.group(0))
            self.i = m0.end()
        while self.i < self.n:
            c = self.s[self.i]
            if c == '"':
                self.i += 1
                return "".join(out)
            if ord(c) < 0x20:
                fail("JSON unescaped control character in string")
            if c == "\\":
                self.i += 1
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
                mc = _STR_CHUNK_RE.match(self.s, self.i)
                if mc is not None:
                    out.append(mc.group(0))
                    self.i = mc.end()
                else:
                    out.append(c)
                    self.i += 1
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
            md = _DIGITS_RE.match(self.s, self.i)
            self.i = md.end()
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
# Native [U2026] Exact GF(2) Binary-Copy Diagram Engine (zero-float, zero-assert)
# ---------------------------------------------------------------------------
XX = {-2: Fraction(1, 1)}
SS = {-3: Fraction(1, 1)}
GOAL = {-1: Fraction(1, 1)}


def _bc(n: int) -> int:
    return n.bit_count()


def _check_mask(v, label: str) -> int:
    require(not isinstance(v, bool) and isinstance(v, int) and v >= 0, f"{label}: expected nonneg int mask")
    require(v.bit_length() <= MAX_BIT_WIDTH, f"{label}: bit-width exceeds {MAX_BIT_WIDTH}")
    return v


def _check_mask_tuple(rows, label: str):
    require(isinstance(rows, (list, tuple)), f"{label}: expected mask list")
    return tuple(_check_mask(x, label) for x in rows)


def lin(*terms):
    out = {}
    for k, row in terms:
        kf = k if isinstance(k, Fraction) else Fraction(k, 1)
        if kf == 0:
            continue
        for i, v in row.items():
            nv = out.get(i, Fraction(0, 1)) + kf * v
            if nv:
                out[i] = nv
            elif i in out:
                del out[i]
    return out


def add(*a):
    return lin(*[(1, x) for x in a])


def diff(a, b):
    return lin((1, a), (-1, b))


def times(k, a):
    return lin((k, a))


def indices(a: int):
    while a:
        b = a & -a
        yield b.bit_length() - 1
        a ^= b


def reduce_vec(v: int, w) -> int:
    for r in w:
        if (v >> (r.bit_length() - 1)) & 1:
            v ^= r
    return v


@lru_cache(maxsize=300000)
def space(rows):
    basis = {}
    for value in rows:
        require(value >= 0 and value.bit_length() <= MAX_BIT_WIDTH, "space vector out of bit-width bounds")
        v = reduce_vec(value, tuple(basis[k] for k in sorted(basis, reverse=True)))
        if v:
            k = v.bit_length() - 1
            for i, old in list(basis.items()):
                if (old >> k) & 1:
                    basis[i] ^= v
            basis[k] = v
    return tuple(basis[k] for k in sorted(basis, reverse=True))


def join(w, *v):
    return space(w + tuple(v))


def supp(w) -> int:
    s = 0
    for v in w:
        s |= v
    return s


def parts(w):
    blocks = []
    for r in w:
        block = r
        other = []
        for b in blocks:
            if b & r:
                block |= b
            else:
                other.append(b)
        blocks = other + [block]
    return blocks


def remap(v: int, ii) -> int:
    out = 0
    for j, i in enumerate(ii):
        if (v >> i) & 1:
            out |= 1 << j
    return out


def orth(w, n: int):
    piv = {v.bit_length() - 1 for v in w}
    rows = []
    for j in range(n):
        if j not in piv:
            acc = 1 << j
            for v in w:
                if (v >> j) & 1:
                    acc |= 1 << (v.bit_length() - 1)
            rows.append(acc)
    return space(tuple(rows))


@lru_cache(maxsize=150000)
def basis_histogram(counts):
    order = len(counts)

    def walk(seq):
        if len(seq) == order:
            return tuple(counts[i] for i in seq)
        candidates = [
            (tuple(counts[z ^ i] for i in seq), z)
            for z in range(1, order)
            if z not in seq
        ]
        best = max(v for v, _ in candidates)
        return max(
            walk(seq + tuple(z ^ i for i in seq)) for v, z in candidates if v == best
        )

    return walk((0,))


@lru_cache(maxsize=125000)
def compact_key(W, bits):
    n = len(bits)
    dual = 2 * len(W) > n
    cols = orth(W, n) if dual else W
    r = len(cols)
    if r >= 5:
        for side, code in (("parallel", W), ("series", orth(W, n))):
            groups = {}
            for i in range(n):
                col = 0
                for j, v in enumerate(code):
                    if (v >> i) & 1:
                        col |= 1 << j
                groups.setdefault(col, []).append(i)
            if all(len(g) == 1 for g in groups.values()):
                continue
            glist = list(groups.values())
            ii = tuple(g[0] for g in glist)
            small = space(tuple(remap(v, ii) for v in code))
            if side == "series":
                small = orth(small, len(glist))
            labels = tuple(
                bits[g[0]] if len(g) == 1 else repr((side, sorted(bits[i] for i in g)))
                for g in glist
            )
            return ("collapsed", n, side, compact_key(small, labels))
        return ("label", bits, W)
    palette = sorted(set(bits))
    k = len(palette)
    p_idx = {c: idx for idx, c in enumerate(palette)}
    counts = [[0] * k for _ in range(1 << r)]
    for j, c in enumerate(bits):
        v = 0
        for i, a in enumerate(cols):
            if (a >> j) & 1:
                v |= 1 << i
        counts[v][p_idx[c]] += 1
    counts_t = tuple(map(tuple, counts))
    return (n, dual, r, tuple(palette), basis_histogram(counts_t))


@lru_cache(maxsize=250000)
def code_key(w, colors):
    ii = tuple(indices(supp(w)))
    bits = tuple(colors[i] for i in ii)
    W = tuple(remap(v, ii) for v in w)
    return compact_key(W, bits)


def flag(w, v: int):
    w = space(tuple(w))
    v = reduce_vec(v, w)
    require(v != 0, "posterior has determined output")
    keep = v
    for b in parts(w):
        if b & v:
            keep |= b
    return tuple(r for r in w if r & keep), v


def decode_f(f):
    require(isinstance(f, (list, tuple)) and len(f) == 2, "invalid flag encoding")
    return flag(_check_mask_tuple(f[0], "flag.w"), _check_mask(f[1], "flag.v"))


def shifted(f, n: int):
    w, v = f
    require(n >= 0 and (supp(w) | v).bit_length() + n <= MAX_BIT_WIDTH, "shifted mask exceeds bit-width")
    return tuple(r << n for r in w), v << n


def intersection(w, z):
    piv = {}
    common = []
    for a in w:
        b = reduce_vec(a, z)
        while b:
            k = b.bit_length() - 1
            if k not in piv:
                piv[k] = (b, a)
                break
            c, t = piv[k]
            b ^= c
            a ^= t
        else:
            common.append(a)
    return space(tuple(common))


def pair_mask(v: int) -> int:
    mask = 0
    for i in indices(v):
        mask |= 1 << (i // 2)
    return mask


def paired_blocks(w):
    masks = parts(space(tuple(w)))
    result = []
    for b in masks:
        b = pair_mask(b)
        other = []
        for t in result:
            if b & t:
                b |= t
            else:
                other.append(t)
        result = other + [b]
    return result


@lru_cache(maxsize=50000)
def pair_key(w, v=None):
    used = tuple(indices(pair_mask(supp(w) | (v or 0))))
    n = len(used)
    require(n <= 6, "pair_key width > 6")
    best = None
    for perm in permutations(used):
        for flips in range(1 << n):
            def transform(a: int) -> int:
                out = 0
                for j, i in enumerate(perm):
                    pair = (a >> (2 * i)) & 3
                    if (flips >> j) & 1:
                        pair ^= pair >> 1
                    out |= pair << (2 * j)
                return out

            z = space(tuple(transform(a) for a in w))
            key = z if v is None else (z, reduce_vec(transform(v), z))
            if best is None or key < best:
                best = key
    return best


@lru_cache(maxsize=1)
def cluster_permutations():
    perms = []
    for exchange, s0, s1, f0, f1 in product(range(2), range(2), range(2), range(4), range(4)):
        table = []
        for v in range(64):
            image = 0
            for j in range(2):
                block = (v >> (3 * j)) & 7
                c, a, b = block & 1, (block >> 1) & 1, block >> 2
                flip = (f0, f1)[j]
                c ^= (a & (flip & 1)) ^ (b & (flip >> 1))
                if (s0, s1)[j]:
                    a, b = b, a
                image |= (c | (a << 1) | (b << 2)) << (3 * (j ^ exchange))
            table.append(image)
        perms.append(tuple(table))
    return perms


@lru_cache(maxsize=2048)
def cluster_key(w):
    return min(space(tuple(table[v] for v in w)) for table in cluster_permutations())


class Diagram:
    ALLOWED_KL_TAGS = frozenset({
        "minor", "column_gain", "klupper", "sub", "pos", "fiberpos",
        "cond", "revcond", "bridge", "conv", "revconv",
        "klpos", "klflag", "shearer", "lift_ineq", "channel_loss",
        "triangle", "noise_gain", "series_gain", "cyc",
        "klself_match", "klself_mix", "klself_ensemble",
    })
    ALLOWED_INNER_TAGS = frozenset({
        "x", "s", "minor", "column_gain", "direct", "usub_multi", "uinfo", "uminfo",
        "sub", "usub", "pos", "fiberpos", "drop", "reflect",
        "cond", "revcond", "ucond", "urevcond", "anycyc",
        "psub", "pcond", "prevcond", "bridge", "pconv", "prevconv",
        "pcyc", "pmatch", "pmix", "conv", "revconv",
        "ensemble", "match", "mix", "cyc", "ucyc", "rotate",
        "shearer", "ushearer", "cluster_sub", "lift_ineq",
        "channel_loss", "triangle", "noise_gain", "series_gain",
    })

    def __init__(self, mode: str) -> None:
        require(mode in ("one", "gen", "outer", "inner", "kl"), "invalid Diagram mode")
        self.mode = mode
        self.symbols = {}
        self.colors = ("X",) * 256
        self.ref = mode == "one"
        self.kl = mode == "kl"
        if mode == "gen":
            self.colors = tuple("XY"[i % 2] for i in range(256))
        self.special = ("C",) + self.colors
        self.kl_cap = None
        self._H_cache = {}
        self._U_cache = {}
        self._R_cache = {}
        self._RU_cache = {}
        self._PH_cache = {}
        self._PR_cache = {}

    def var(self, k):
        sid = self.symbols.get(k)
        if sid is None:
            sid = len(self.symbols) + 1
            self.symbols[k] = sid
        return {sid: Fraction(1, 1)}

    def H(self, w):
        w = space(w)
        res = self._H_cache.get(w)
        if res is not None:
            return res
        out = []
        for b in parts(w):
            z = tuple(v for v in w if v & b)
            if self.ref or _bc(b) > 1:
                key = code_key(z, self.colors)
                if self.mode == "gen":
                    swapped = tuple("Y" if c == "X" else "X" for c in self.colors)
                    k2 = code_key(z, swapped)
                    if repr(k2) < repr(key):
                        key = k2
                out.append(self.var(("H", key)))
        res = add(*out)
        self._H_cache[w] = res
        return res

    def U(self, w):
        require(self.mode == "inner", "U requires inner mode")
        w = space(w)
        res = self._U_cache.get(w)
        if res is not None:
            return res
        p = space(tuple(v >> 1 for v in w))
        if not w:
            res = {}
        elif 1 in w:
            res = add(diff(SS, XX), self.H(p))
        elif len(w) == 1 and _bc(w[0] >> 1) == 1:
            res = times(Fraction(1, 2), SS)
        else:
            res = self.var(("U", code_key(p, self.colors)))
        self._U_cache[w] = res
        return res

    def h(self, f):
        w, v = f
        return diff(self.H(join(w, v)), self.H(w))

    def R(self, f):
        w, v = flag(*f)
        if not w and _bc(v) == 1:
            return {}
        require(not self.ref, "R forbidden in ref mode")
        ck = (w, v)
        res = self._R_cache.get(ck)
        if res is not None:
            return res
        enc = space(tuple(a << 1 for a in w) + ((v << 1) | 1,))
        key = code_key(enc, self.special)
        if self.mode == "gen":
            swapped = ("C",) + tuple("Y" if c == "X" else "X" for c in self.colors)
            k2 = code_key(enc, swapped)
            if repr(k2) < repr(key):
                key = k2
        res = self.var(("R", key))
        self._R_cache[ck] = res
        return res

    def hu(self, w, v: int):
        return diff(self.U(join(w, v)), self.U(w))

    def RU(self, w, v: int):
        require(self.mode == "inner" and reduce_vec(v, w) != 0, "RU invalid")
        w = space(w)
        ck = (w, reduce_vec(v, w))
        res = self._RU_cache.get(ck)
        if res is not None:
            return res
        if 1 in w:
            res = self.R((space(tuple(t >> 1 for t in w)), v >> 1))
        else:
            p = space(tuple(t >> 1 for t in w))
            bare = tuple(t << 1 for t in p)
            u = 1 if not reduce_vec(v >> 1, p) else ((v >> 1) << 1)
            z = space(tuple(a << 1 for a in bare) + ((u << 1) | 1,))
            res = self.var(("RU", code_key(z, ("mark",) + self.special)))
        self._RU_cache[ck] = res
        return res

    def PH(self, w):
        require(self.mode == "inner", "PH requires inner mode")
        w = space(w)
        res = self._PH_cache.get(w)
        if res is not None:
            return res
        terms = []
        for b in paired_blocks(w):
            z = tuple(r for r in w if pair_mask(r) & b)
            if _bc(b) == 1:
                idx = next(indices(b))
                terms.append(self.U(tuple(r >> (2 * idx) for r in z)))
            else:
                terms.append(self.var(("PH", pair_key(z))))
        res = add(*terms)
        self._PH_cache[w] = res
        return res

    def ph(self, w, v: int):
        return diff(self.PH(join(w, v)), self.PH(w))

    def PR(self, w, v: int):
        w = space(w)
        v = reduce_vec(v, w)
        require(v != 0, "PR determined output")
        ck = (w, v)
        res = self._PR_cache.get(ck)
        if res is not None:
            return res
        used = pair_mask(v)
        for b in paired_blocks(w):
            if b & used:
                used |= b
        z = tuple(r for r in w if pair_mask(r) & used)
        if _bc(used) == 1:
            i = 2 * next(indices(used))
            res = self.RU(tuple(r >> i for r in z), v >> i)
        else:
            res = self.var(("PR", pair_key(z, v)))
        self._PR_cache[ck] = res
        return res

    def pcost(self, f):
        return diff(self.PR(*f), self.ph(*f))

    def pd(self, f, g):
        w, v = f
        z, u = g
        require((pair_mask(supp(w) | v) & pair_mask(supp(z) | u)) == 0, "pd overlapping supports")
        base = space(w + z)
        return lin(
            (1, self.ph(base, v ^ u)),
            (Fraction(-1, 2), self.ph(w, v)),
            (Fraction(-1, 2), self.ph(z, u)),
        )

    def distance(self, f, g):
        w, v = f
        z, u = g
        require(((supp(w) | v) & (supp(z) | u)) == 0, "distance overlapping supports")
        base = space(w + z)
        return lin(
            (1, self.H(join(base, v ^ u))),
            (-1, self.H(base)),
            (Fraction(-1, 2), self.h(f)),
            (Fraction(-1, 2), self.h(g)),
        )

    def cost(self, f):
        if self.kl:
            return add(times(2, self.R(f)), self.h(f))
        return diff(self.R(f), self.h(f))

    def cyclic(self, H_fn, w, v: int, k):
        require(
            len(w) == len(k) + 1
            and all(reduce_vec(a, w) == 0 for a in k)
            and reduce_vec(v, w) != 0,
            "cyclic preconditions failed",
        )
        b = next(t for t in w if reduce_vec(t, k))
        sides = add(H_fn(join(k, v)), H_fn(join(k, v ^ b)))
        top = H_fn(join(w, v))
        x = lin((1, sides), (-1, top), (-1, H_fn(k)))
        s = lin((2, H_fn(w)), (1, sides), (-2, top), (-2, H_fn(k)))
        return x, s

    def cluster_entropy(self, w):
        require(self.mode == "inner", "cluster_entropy requires inner mode")
        w = space(tuple(w))
        require((supp(w) >> 6) == 0, "cluster_entropy width > 6")
        if all((r & 7) == 0 or (r & 56) == 0 for r in w):
            return add(
                self.U(tuple(r for r in w if r & 7)),
                self.U(tuple(r >> 3 for r in w if r & 56)),
            )
        return self.var(("cluster", cluster_key(w)))

    def substituted_inequality(self, input_flag, name):
        f = decode_f(input_flag)
        require(isinstance(name, (list, tuple)) and len(name) >= 1, "lift_ineq invalid inner name")
        require(
            name[0] in (
                "minor", "column_gain", "pos", "direct", "sub",
                "channel_loss", "triangle", "noise_gain", "series_gain", "fiberpos",
            ),
            f"lift_ineq disallowed inner tag: {name[0]}",
        )
        width = (supp(f[0]) | f[1]).bit_length()
        if self.mode == "gen":
            width += width % 2

        def lift(rows, output: int = 0):
            active = tuple(indices(supp(rows) | output))
            copies = {j: shifted(f, width * j) for j in active}
            labels = space(tuple(t for z, _ in copies.values() for t in z))

            def vector(r: int) -> int:
                acc = 0
                for j in indices(r):
                    acc += copies[j][1]
                return acc

            return labels, space(labels + tuple(vector(r) for r in rows)), vector(output)

        def entropy(w):
            w = space(tuple(w))
            labels, top, _ = lift(w)
            return lin((1, self.H(top)), (-1, self.H(labels)), (-len(w), self.h(f)))

        def potential(g):
            _, w, v = lift(*g)

            def value(state):
                if self.kl:
                    return add(self.cost(state), self.h(state))
                return self.R(state)

            return diff(value((w, v)), value(f))

        child = Diagram("outer")
        child.H = entropy
        child.R = potential
        return child.row(name, Fraction(0, 1), [], enforce_policy=False)

    def row(self, name, c: Fraction, ab, enforce_policy: bool = True):
        require(isinstance(name, (list, tuple)) and len(name) >= 1 and isinstance(name[0], str), "malformed row spec")
        tag = name[0]
        a = name[1:]
        if enforce_policy:
            if self.mode == "kl":
                require(tag in self.ALLOWED_KL_TAGS, f"Disallowed tag in kl mode: {tag}")
            elif self.mode == "inner":
                require(tag in self.ALLOWED_INNER_TAGS, f"Disallowed tag in inner mode: {tag}")
        if tag.startswith("klself_"):
            require(self.mode == "kl" and tag[7:] in ("match", "mix", "ensemble"), f"Invalid klself tag: {tag}")
            require(self.kl_cap is not None and self.kl_cap > 0, "kl_cap must be strictly positive")
            return self.row([tag[7:], *a], self.kl_cap, ab, enforce_policy=False)
        if tag in ("shearer", "ushearer"):
            require(len(a) == 2, f"{tag}: arity")
            k = space(_check_mask_tuple(a[0], f"{tag}.k"))
            forms = _check_mask_tuple(a[1], f"{tag}.forms")
            top = space(k + forms)
            require(2 <= len(forms) <= 64 and len(top) == len(k) + len(forms), f"{tag}: independence failed")
            H_fn = self.U if tag == "ushearer" else self.H
            faces = [H_fn(space(k + forms[:j] + forms[j + 1 :])) for j in range(len(forms))]
            return lin(*[(1, face) for face in faces], (1 - len(forms), H_fn(top)), (-1, H_fn(k)))
        if tag == "cluster_sub":
            require(len(a) == 2, "cluster_sub: arity")
            w = space(_check_mask_tuple(a[0], "cluster_sub.w"))
            z = space(_check_mask_tuple(a[1], "cluster_sub.z"))
            h_fn = self.cluster_entropy
            return lin((1, h_fn(w)), (1, h_fn(z)), (-1, h_fn(intersection(w, z))), (-1, h_fn(space(w + z))))
        if tag == "lift_ineq":
            require(len(a) == 2, "lift_ineq: arity")
            return self.substituted_inequality(a[0], a[1])
        if tag == "channel_loss":
            require(len(a) == 5, "channel_loss: arity")
            w = space(_check_mask_tuple(a[0], "channel_loss.w"))
            v = _check_mask(a[1], "channel_loss.v")
            k = space(_check_mask_tuple(a[2], "channel_loss.k"))
            shift = _check_mask(a[3], "channel_loss.shift")
            noise = a[4]
            require(
                all(reduce_vec(r, w) == 0 for r in k)
                and reduce_vec(shift, w) == 0
                and reduce_vec(v, w) != 0,
                "channel_loss subspace preconditions",
            )
            fine, coarse = (w, v), (k, v ^ shift)
            z, u = decode_f(noise)
            require(((supp(w) | v | shift) & (supp(z) | u)) == 0, "channel_loss noise support overlap")

            def noisy(f_in):
                labels, output = f_in
                return space(labels + z), output ^ u

            return lin(
                (1, self.h(coarse)), (-1, self.h(fine)),
                (-1, self.h(noisy(coarse))), (1, self.h(noisy(fine))),
            )
        if tag in ("triangle", "noise_gain", "series_gain"):
            require(len(a) == 3, f"{tag}: arity")
            f0, g0, h0 = decode_f(a[0]), decode_f(a[1]), decode_f(a[2])
            copies = []
            offset = 0
            for z in (f0, g0, h0):
                copies.append(shifted(z, offset))
                offset += (supp(z[0]) | z[1]).bit_length()
                if self.mode == "gen":
                    offset += offset % 2
            f, g, h_f = copies
            if tag == "triangle":
                return lin((1, self.distance(f, g)), (1, self.distance(g, h_f)), (-1, self.distance(f, h_f)))

            def combine(p, q):
                w1, v1 = p
                z1, u1 = q
                if tag == "noise_gain":
                    return space(w1 + z1), v1 ^ u1
                return join(space(w1 + z1), v1 ^ u1), v1

            left, right = combine(f, g), combine(g, h_f)
            total = combine(left, h_f)
            row = lin((1, self.h(left)), (1, self.h(right)), (-1, self.h(g)), (-1, self.h(total)))
            return row if tag == "noise_gain" else times(-1, row)
        if tag in ("x", "s"):
            require(self.mode == "inner", f"{tag}: requires inner mode")
            return XX if tag == "x" else SS
        if tag in ("minor", "column_gain"):
            w = space(_check_mask_tuple(a[0], f"{tag}.w"))
            full = supp(w)

            def restrict(mask: int, shorten: bool):
                if shorten:
                    return intersection(w, tuple(1 << i for i in reversed(tuple(indices(mask)))))
                return space(tuple(r & mask for r in w))

            if tag == "minor":
                require(len(a) == 2, "minor: arity")
                cut = _check_mask(a[1], "minor.cut")
                require((cut & ~full) == 0, "minor cut outside support")
                return lin((1, self.H(w)), (-1, self.H(restrict(cut, True))), (-1, self.H(restrict(full ^ cut, False))))
            require(len(a) == 4, "column_gain: arity")
            direction = a[1]
            mask = _check_mask(a[2], "column_gain.mask")
            j = parse_bounded_int(a[3], 0, MAX_BIT_WIDTH - 1, "column_gain.j")
            bit = 1 << j
            require(direction in ("delete", "contract") and (full & bit) != 0, "column_gain direction/bit")
            require((mask & ~full) == 0 and (mask & bit) == 0, "column_gain mask")
            shorten = direction == "contract"
            small = restrict(mask, shorten)
            ext = restrict(mask | bit, shorten)
            large = restrict(full ^ bit, shorten)
            step = 1 if shorten else 0
            require(len(ext) == len(small) + step and len(w) == len(large) + step, "column_gain rank step")
            return lin((1, self.H(ext)), (-1, self.H(small)), (1, self.H(large)), (-1, self.H(w)))
        if tag == "klupper":
            require(self.mode == "kl" and len(a) == 2, "klupper invalid")
            f = decode_f(a[0])
            w, v = f
            rep = _check_mask(a[1], "klupper.rep")
            require(reduce_vec(v, w) != 0 and reduce_vec(rep ^ v, w) == 0, "klupper rep invalid")
            return lin((1, self.H((rep,))), (-1, self.h((w, v))), (-1, self.R((w, v))))
        if tag == "direct":
            require(self.mode in ("outer", "inner", "gen") and len(a) == 2, "direct invalid")
            f_raw, rep_raw = a
            require(isinstance(f_raw, (list, tuple)) and len(f_raw) == 2, "direct flag")
            w = space(_check_mask_tuple(f_raw[0], "direct.w"))
            v = _check_mask(f_raw[1], "direct.v")
            rep = _check_mask(rep_raw, "direct.rep")
            require(reduce_vec(v, w) != 0 and reduce_vec(rep ^ v, w) == 0, "direct rep invalid")
            return diff(times(2, self.H((rep,))), self.R((w, v)))
        if tag == "usub_multi":
            require(self.mode == "inner" and len(a) == 1 and isinstance(a[0], (list, tuple)), "usub_multi invalid")
            blocks = [space(_check_mask_tuple(block, "usub_multi.blk")) for block in a[0]]
            require(1 <= len(blocks) <= 33, "usub_multi block count")
            top = space(tuple(v for block in blocks for v in block))
            require(len(top) == sum(len(b) for b in blocks), "usub_multi independence")
            return diff(add(*(self.U(block) for block in blocks)), self.U(top))
        if tag == "uinfo":
            require(self.mode == "inner" and len(a) == 2 and isinstance(a[1], (list, tuple)), "uinfo invalid")
            w = space(_check_mask_tuple(a[0], "uinfo.w"))
            blocks = [space(_check_mask_tuple(b, "uinfo.b")) for b in a[1]]
            require(1 not in w and len(blocks) > 0, "uinfo blocks")
            used = 0
            for b in blocks:
                mask = supp(b) >> 1
                require(mask != 0 and (used & mask) == 0 and 1 not in b, "uinfo disjoint")
                used |= mask
            total = space(tuple(v for b in blocks for v in b))
            require(all(reduce_vec(v, total) == 0 for v in w), "uinfo containment")

            def information(z):
                return diff(self.U(z), self.H(space(tuple(v >> 1 for v in z))))

            return diff(add(*(information(b) for b in blocks)), information(w))
        if tag == "uminfo":
            require(self.mode == "inner" and len(a) == 1, "uminfo invalid")
            w = space(_check_mask_tuple(a[0], "uminfo.w"))
            require(1 not in w, "uminfo 1 in w")
            projected = space(tuple(v >> 1 for v in w))
            count = _bc(supp(projected))
            return lin((Fraction(count, 2), SS), (1, self.H(projected)), (-1, self.U(w)))
        if tag in ("sub", "usub"):
            require(len(a) == 2, f"{tag}: arity")
            w = space(_check_mask_tuple(a[0], f"{tag}.w"))
            z = space(_check_mask_tuple(a[1], f"{tag}.z"))
            H_fn = self.U if tag == "usub" else self.H
            return lin((1, H_fn(w)), (1, H_fn(z)), (-1, H_fn(intersection(w, z))), (-1, H_fn(space(w + z))))
        if tag == "pos":
            require(not self.ref and len(a) == 1, "pos invalid")
            return self.H(space(_check_mask_tuple(a[0], "pos.w")))
        if tag == "fiberpos":
            require(not self.ref and len(a) == 2, "fiberpos invalid")
            f_raw = a[0]
            require(isinstance(f_raw, (list, tuple)) and len(f_raw) == 2, "fiberpos flag")
            f = (space(_check_mask_tuple(f_raw[0], "fiberpos.w")), _check_mask(f_raw[1], "fiberpos.v"))
            matrix = space(_check_mask_tuple(a[1], "fiberpos.m"))
            width = (supp(f[0]) | f[1]).bit_length()
            if self.mode == "gen":
                width += width % 2
            copies = [shifted(f, width * j) for j in range(supp(matrix).bit_length())]
            labels = space(tuple(t for w0, _ in copies for t in w0))
            top_rows = []
            for r in matrix:
                acc = 0
                for j in indices(r):
                    acc += copies[j][1]
                top_rows.append(acc)
            top = space(labels + tuple(top_rows))
            return lin((1, self.H(top)), (-1, self.H(labels)), (-len(matrix), self.h(f)))
        if tag == "drop":
            require(len(a) == 1, "drop: arity")
            w = space(_check_mask_tuple(a[0], "drop.w"))
            require(1 not in w, "drop 1 in w")
            return diff(self.U(w), self.H(space(tuple(v >> 1 for v in w))))
        if tag == "reflect":
            require(len(a) == 2 and isinstance(a[1], (list, tuple)), "reflect: arity")
            w = space(_check_mask_tuple(a[0], "reflect.w"))
            blocks = [space(_check_mask_tuple(t, "reflect.b")) for t in a[1]]
            require(space(tuple(v for z in blocks for v in z)) == w and sum(len(z) for z in blocks) == len(w), "reflect partition")

            def flip(z):
                return space(tuple(v ^ (_bc(v >> 1) & 1) for v in z))

            q = flip(w)
            return lin(
                *[(1, self.U(z)) for z in blocks + [flip(z) for z in blocks]],
                (-1, self.U(intersection(w, q))),
                (-1, self.U(space(w + q))),
            )
        if tag in ("cond", "revcond"):
            require(len(a) == 4, f"{tag}: arity")
            w = space(_check_mask_tuple(a[0], f"{tag}.w"))
            v = _check_mask(a[1], f"{tag}.v")
            z = space(_check_mask_tuple(a[2], f"{tag}.z"))
            shift = _check_mask(a[3], f"{tag}.shift")
            require(
                all(reduce_vec(t, w) == 0 for t in z) and reduce_vec(shift, w) == 0 and reduce_vec(v, w) != 0,
                f"{tag}: preconditions",
            )
            f, g = (w, v), (z, v ^ shift)
            loss = diff(self.h(g), self.h(f))
            dr = diff(self.R(g), self.R(f))
            if self.kl:
                return times(-1, dr) if tag == "cond" else add(dr, loss)
            return dr if tag == "cond" else diff(times(2, loss), dr)
        if tag in ("ucond", "urevcond"):
            require(len(a) == 4, f"{tag}: arity")
            w = space(_check_mask_tuple(a[0], f"{tag}.w"))
            v = _check_mask(a[1], f"{tag}.v")
            z = space(_check_mask_tuple(a[2], f"{tag}.z"))
            shift = _check_mask(a[3], f"{tag}.shift")
            require(
                all(reduce_vec(t, w) == 0 for t in z) and reduce_vec(shift, w) == 0 and reduce_vec(v, w) != 0,
                f"{tag}: preconditions",
            )
            dr = diff(self.RU(z, v ^ shift), self.RU(w, v))
            loss = diff(self.hu(z, v ^ shift), self.hu(w, v))
            return dr if tag == "ucond" else diff(times(2, loss), dr)
        if tag == "anycyc":
            require(len(a) == 4, "anycyc: arity")
            w = space(_check_mask_tuple(a[0], "anycyc.w"))
            v = _check_mask(a[1], "anycyc.v")
            k = space(_check_mask_tuple(a[2], "anycyc.k"))
            idx = parse_bounded_int(a[3], 0, len(ab) - 1, "anycyc.i")
            x, s = self.cyclic(self.U, w, v, k)
            aa, bb = ab[idx]
            return lin((aa, x), (bb, s), (1, self.RU(w, v)), (-1, self.hu(w, v)), (-1, GOAL))
        if tag == "psub":
            require(len(a) == 2, "psub: arity")
            w = space(_check_mask_tuple(a[0], "psub.w"))
            z = space(_check_mask_tuple(a[1], "psub.z"))
            return lin((1, self.PH(w)), (1, self.PH(z)), (-1, self.PH(intersection(w, z))), (-1, self.PH(space(w + z))))
        if tag in ("pcond", "prevcond"):
            require(len(a) == 4, f"{tag}: arity")
            w = space(_check_mask_tuple(a[0], f"{tag}.w"))
            v = _check_mask(a[1], f"{tag}.v")
            z = space(_check_mask_tuple(a[2], f"{tag}.z"))
            shift = _check_mask(a[3], f"{tag}.shift")
            require(
                all(reduce_vec(t, w) == 0 for t in z) and reduce_vec(shift, w) == 0 and reduce_vec(v, w) != 0,
                f"{tag}: preconditions",
            )
            dr = diff(self.PR(z, v ^ shift), self.PR(w, v))
            loss = diff(self.ph(z, v ^ shift), self.ph(w, v))
            return dr if tag == "pcond" else diff(times(2, loss), dr)
        if tag == "bridge":
            require(len(a) == 2, "bridge: arity")
            f, g = decode_f(a[0]), decode_f(a[1])
            w, v = f
            k, u = g
            common = space(w + k + (u ^ v,))
            require(reduce_vec(u, common) != 0, "bridge u determined")
            same = self.h((common, u))
            if self.kl:
                return lin((1, self.R(g)), (-1, self.R(f)), (1, self.h(g)), (-1, same))
            return lin((1, self.R(g)), (-1, self.R(f)), (2, self.h(f)), (-2, same))
        if tag in ("pconv", "prevconv"):
            require(len(a) == 2, f"{tag}: arity")
            f = (space(_check_mask_tuple(a[0][0], f"{tag}.f.w")), _check_mask(a[0][1], f"{tag}.f.v"))
            g = (space(_check_mask_tuple(a[1][0], f"{tag}.g.w")), _check_mask(a[1][1], f"{tag}.g.v"))
            self.pd(f, g)
            z = (space(f[0] + g[0]), f[1] ^ g[1])
            gain = diff(self.ph(*z), self.ph(*f))
            dr = diff(self.PR(*z), self.PR(*f))
            return dr if tag == "prevconv" else diff(times(2, gain), dr)
        if tag == "pcyc":
            require(len(a) == 4, "pcyc: arity")
            w = space(_check_mask_tuple(a[0], "pcyc.w"))
            v = _check_mask(a[1], "pcyc.v")
            k = space(_check_mask_tuple(a[2], "pcyc.k"))
            idx = parse_bounded_int(a[3], 0, len(ab) - 1, "pcyc.i")
            x, s = self.cyclic(self.PH, w, v, k)
            aa, bb = ab[idx]
            return lin((aa, x), (bb, s), (1, self.pcost((w, v))), (-1, GOAL))
        if tag in ("pmatch", "pmix"):
            f = (space(_check_mask_tuple(a[0][0], f"{tag}.f.w")), _check_mask(a[0][1], f"{tag}.f.v"))
            n = 2 * pair_mask(supp(f[0]) | f[1]).bit_length()
            df = self.pd(f, shifted(f, n))
            if tag == "pmatch":
                return lin((c, df), (1, self.pcost(f)), (-1, GOAL))
            require(len(a) == 3, "pmix: arity")
            g = (space(_check_mask_tuple(a[1][0], "pmix.g.w")), _check_mask(a[1][1], "pmix.g.v"))
            p = parse_rat(a[2], "pmix.p")
            require(Fraction(0) < p < Fraction(1), "pmix.p out of (0,1)")
            q = Fraction(1) - p
            ng = 2 * pair_mask(supp(g[0]) | g[1]).bit_length()
            dg = self.pd(g, shifted(g, ng))
            return lin(
                (p, self.pcost(f)), (q, self.pcost(g)),
                (c * p * p, df), (c * 2 * p * q, self.pd(f, shifted(g, n))),
                (c * q * q, dg), (-1, GOAL),
            )
        if tag in ("conv", "revconv"):
            require(len(a) == 2, f"{tag}: arity")
            f, g = decode_f(a[0]), decode_f(a[1])
            require(((supp(f[0]) | f[1]) & (supp(g[0]) | g[1])) == 0, f"{tag}: overlapping supports")
            z = (space(f[0] + g[0]), f[1] ^ g[1])
            gain = diff(self.h(z), self.h(f))
            dr = diff(self.R(z), self.R(f))
            if self.kl:
                return times(-1, dr) if tag == "conv" else add(dr, gain)
            return diff(times(2, gain), dr) if tag == "conv" else dr
        if tag in ("klpos", "klflag"):
            require(self.kl, f"{tag}: requires kl mode")
            f = decode_f(a[0])
            if tag == "klpos":
                require(len(a) == 1, "klpos: arity")
                return self.R(f)
            require(len(a) == 4, "klflag: arity")
            z = space(_check_mask_tuple(a[1], "klflag.larger"))
            idx = parse_bounded_int(a[2], 0, MAX_BIT_WIDTH - 1, "klflag.idx")
            shift = _check_mask(a[3], "klflag.shift")
            w, v = f
            require(
                all(reduce_vec(t, z) == 0 for t in w) and reduce_vec(v, z) != 0 and reduce_vec(shift, z) == 0,
                "klflag preconditions",
            )
            u = v ^ shift
            require(((u >> idx) & 1) != 0, "klflag idx bit")
            k = intersection(z, space(tuple(1 << j for j in indices(supp(z)) if j != idx)))
            return lin((1, self.h((k, u))), (-1, self.h((z, u))), (-1, self.R(f)))
        if tag == "ensemble":
            require(len(a) == 1 and isinstance(a[0], (list, tuple)) and len(a[0]) > 0, "ensemble: arity")
            families = [(decode_f(f_spec), parse_rat(p_s, "ensemble.p")) for f_spec, p_s in a[0]]
            require(all(p > 0 for _, p in families) and sum((p for _, p in families), Fraction(0)) == Fraction(1), "ensemble weights")
            terms = [(-1, GOAL)]
            for f, p in families:
                terms.append((p, self.cost(f)))
                n = (supp(f[0]) | f[1]).bit_length()
                for g, q in families:
                    terms.append((c * p * q, self.distance(f, shifted(g, n))))
            return lin(*terms)
        if tag in ("match", "mix"):
            require(len(a) >= 2, f"{tag}: arity")
            f, g = decode_f(a[0]), decode_f(a[1])

            def duplicate(z):
                n = (supp(z[0]) | z[1]).bit_length()
                return shifted(z, n)

            if tag == "match":
                require(len(a) == 2 and f == g, "match requires f == g")
                require(not (not f[0] and _bc(f[1]) == 1), "Forbidden trivial self-match tautology")
                return lin((c, self.distance(f, duplicate(f))), (1, self.cost(f)), (-1, GOAL))
            require(len(a) == 3, "mix: arity")
            p = parse_rat(a[2], "mix.p")
            require(Fraction(0) < p < Fraction(1), "mix.p out of (0,1)")
            q = Fraction(1) - p
            return lin(
                (p, self.cost(f)), (q, self.cost(g)),
                (c * p * p, self.distance(f, duplicate(f))),
                (c * 2 * p * q, self.distance(f, g)),
                (c * q * q, self.distance(g, duplicate(g))),
                (-1, GOAL),
            )
        if tag in ("cyc", "ucyc"):
            require(len(a) == 4, f"{tag}: arity")
            w = space(_check_mask_tuple(a[0], f"{tag}.w"))
            v = _check_mask(a[1], f"{tag}.v")
            k = space(_check_mask_tuple(a[2], f"{tag}.k"))
            idx = parse_bounded_int(a[3], 0, len(ab) - 1, f"{tag}.i")
            if tag == "ucyc":
                require(1 in w and 1 not in k, "ucyc 1-bit check")
                f = (space(tuple(t >> 1 for t in w)), v >> 1)
                H_fn = self.U
            else:
                f = (w, v)
                H_fn = self.H
            x, s = self.cyclic(H_fn, w, v, k)
            aa, bb = ab[idx]
            return lin((aa, x), (bb, s), (1, self.cost(f)), (-1, GOAL))
        if tag == "rotate":
            require(self.mode == "inner" and len(a) == 1, "rotate invalid")
            idx = parse_bounded_int(a[0], 0, len(ab) - 1, "rotate.i")
            aa, bb = ab[idx]
            return lin((Fraction(1) + bb, XX), ((Fraction(1) + aa + bb) * Fraction(1, 2), SS), (-1, GOAL))
        fail(f"Unsupported or disallowed row tag: {tag}")

    def primary(self):
        return self.H((3,))


def check_elementary_identities() -> None:
    m = Diagram("one")
    m.colors = tuple(str(i) for i in range(256))
    a, b, c, d = 1, 2, 4, 8
    p, q, r, s = a ^ b, c ^ d, a ^ c, a ^ b ^ c ^ d
    cmi = m.row(["sub", list(space((p, s))), list(space((r, s)))], Fraction(0), [], enforce_policy=False)
    primary = lin(
        (1, m.distance(((), p), ((), q))),
        (1, m.distance(((p,), a), ((q,), c))),
        (1, cmi),
        (-1, m.distance(((), a), ((), c))),
        (-1, m.distance(((), b), ((), d))),
    )
    require(not primary, "Four-input elementary identity failed")
    require(Fraction(14, 16) < Fraction(1, 1), "Elementary contraction 14/16 < 1 failed")

    mi = Diagram("inner")
    refl = mi.row(["reflect", [4, 2], [[4], [2]]], Fraction(0), [])
    cond = mi.row(["drop", [6]], Fraction(0), [])
    require(add(refl, cond) == lin((1, XX), (1, SS), (-1, mi.H((3,)))), "Inner reflection+drop identity failed")

    typed = Diagram("gen")
    two_copies = typed.row(["fiberpos", [[], 1], [3]], Fraction(0), [], enforce_policy=False)
    require(two_copies == typed.H((5,)) and two_copies != typed.H((3,)), "Typed fiberpos parity check failed")


def verify_identity_rows(entry, row_vecs, expected) -> int:
    tag = get_req(entry, "id", "entry")
    den_s = get_req(entry, "weight_denominator", f"{tag}")
    weights = get_req(entry, "weights", f"{tag}")
    require(isinstance(weights, list) and len(weights) > 0, f"{tag}: empty weights")
    denominator = parse_strict_uint_str(den_s, f"{tag}.weight_denominator", allow_zero=False)
    require(len(row_vecs) == len(weights), f"{tag}: row_vecs length mismatch")

    totals = {}
    for wpair, rvec in zip(weights, row_vecs):
        require(isinstance(wpair, list) and len(wpair) == 2, f"{tag}: malformed weight pair")
        mult = parse_strict_uint_str(wpair[1], f"{tag}.weight", allow_zero=False)
        for key, coeff in rvec.items():
            d_cnt = totals.get(key)
            if d_cnt is None:
                d_cnt = {}
                totals[key] = d_cnt
            d = coeff.denominator
            d_cnt[d] = d_cnt.get(d, 0) + mult * coeff.numerator

    for key in totals.keys() | expected.keys():
        d_cnt = totals.get(key)
        accum = Fraction(0, 1)
        if d_cnt is not None:
            for d, n in d_cnt.items():
                if n:
                    accum += Fraction(n, d)
        target_val = denominator * expected.get(key, Fraction(0, 1))
        require(accum == target_val, f"{tag}: exact coordinate mismatch at key={key}")
    return len(weights)


def format_decimal_trunc(r: Fraction, digits: int) -> str:
    neg = r < 0
    ar = -r if neg else r
    scale = 10 ** digits
    scaled = (ar.numerator * scale) // ar.denominator
    ip, fp = divmod(scaled, scale)
    return f"{'-' if neg else ''}{ip}.{fp:0{digits}d}"


def verify_header(cert):
    require(isinstance(cert, dict), "root must be JSON object")
    require(get_req(cert, "schema_version", "root") == "c18a_ub_cert_v1", "invalid schema_version")
    require(get_req(cert, "world_record_id", "root") == "WR_85", "invalid world_record_id")
    require(get_req(cert, "constant", "root") == "C_18a", "invalid constant")
    require(get_req(cert, "direction", "root") == "UB", "invalid direction")
    require(get_req(cert, "unconditional", "root") is False, "WR #85 C_18a UB must have unconditional == false")

    sota = get_req(cert, "sota_reference", "root")
    sota_sha = hashlib.sha256(canonical_json_str(sota).encode("utf-8")).hexdigest()
    require(sota_sha == PINNED_SOTA_SHA256, "sota_reference SHA-256 mismatch")

    bridge = get_req(cert, "upstream_bridge", "root")
    bridge_sha = hashlib.sha256(canonical_json_str(bridge).encode("utf-8")).hexdigest()
    require(bridge_sha == PINNED_BRIDGE_SHA256, "upstream_bridge SHA-256 mismatch")
    require(get_req(bridge, "upstream_license", "upstream_bridge") == "MIT", "upstream_bridge must be MIT")

    sota_main = parse_rat(get_req(sota, "live_main_sota_ub", "sota"), "sota.main")
    sota_pr1100 = parse_rat(get_req(sota, "live_pr1100_sota_ub", "sota"), "sota.pr1100")
    sota_pr1062 = parse_rat(get_req(sota, "live_pr1062_sota_ub", "sota"), "sota.pr1062")

    start_cap = parse_rat(get_req(cert, "elementary_start", "root"), "elementary_start")
    require(start_cap == ELEMENTARY_START, "elementary_start must equal 16/1")
    kl_trial = parse_rat(get_req(cert, "kl_trial", "root"), "kl_trial")
    require(kl_trial > 0, "kl_trial must be strictly positive")

    raw_curve = get_req(cert, "kl_curve", "root")
    require(isinstance(raw_curve, list) and len(raw_curve) > 0, "kl_curve nonempty")
    kab = []
    for idx, pair in enumerate(raw_curve):
        require(isinstance(pair, list) and len(pair) == 2, f"kl_curve[{idx}] len 2")
        aa = parse_rat(pair[0], f"kl_curve[{idx}][0]")
        bb = parse_rat(pair[1], f"kl_curve[{idx}][1]")
        require(aa > 0 and bb > 0, f"kl_curve[{idx}] positive")
        kab.append((aa, bb))

    rep = get_req(cert, "reported", "root")
    rep_ckl = parse_rat(get_req(rep, "universal_kl", "reported"), "reported.universal_kl")
    rep_c18 = parse_rat(get_req(rep, "cover", "reported"), "reported.cover")
    require(rep_c18 == Fraction(1) + rep_ckl, "reported cover != 1 + universal_kl")
    require(rep_c18 < sota_pr1062 < sota_pr1100 < sota_main, "reported cover does not strictly beat main & open PRs")

    row_catalog = get_req(cert, "row_catalog", "root")
    require(isinstance(row_catalog, list) and len(row_catalog) > 0, "row_catalog nonempty")
    identities = get_req(cert, "identities", "root")
    require(isinstance(identities, list) and len(identities) > len(kab), "identities count")

    return {
        "sota_sha": sota_sha,
        "bridge_sha": bridge_sha,
        "sota_main": sota_main,
        "sota_pr1100": sota_pr1100,
        "sota_pr1062": sota_pr1062,
        "start_cap": start_cap,
        "kl_trial": kl_trial,
        "kab": kab,
        "rep_ckl": rep_ckl,
        "rep_c18": rep_c18,
        "row_catalog": row_catalog,
        "identities": identities,
    }


def check_reported_bounds(exact_ckl: Fraction, rep, sota_main: Fraction, sota_pr1100: Fraction, sota_pr1062: Fraction):
    rep_ckl = parse_rat(get_req(rep, "universal_kl", "reported"), "reported.universal_kl")
    rep_c18 = parse_rat(get_req(rep, "cover", "reported"), "reported.cover")
    require(rep_c18 == Fraction(1, 1) + rep_ckl, "reported cover != 1 + universal_kl")
    exact_c18 = Fraction(1, 1) + exact_ckl
    require(Fraction(0) < exact_ckl < Fraction(4, 1), "exact_ckl not below 4")
    require(exact_ckl < rep_ckl, "exact_ckl not strictly below reported universal_kl")
    require(exact_c18 < rep_c18 < sota_pr1062 < sota_pr1100 < sota_main, "bounds ordering failed")
    return exact_c18, rep_ckl, rep_c18


def verify_cert_obj(cert, header_only: bool = False):
    check_elementary_identities()
    hdr = verify_header(cert)
    if header_only:
        return hdr

    kab = hdr["kab"]
    kl_trial = hdr["kl_trial"]
    row_catalog = hdr["row_catalog"]
    n_cat = len(row_catalog)
    identities = hdr["identities"]

    m_inner = Diagram("inner")
    inner_cache = {}

    m_kl = Diagram("kl")
    kl_norm = m_kl.primary()
    kl_inv_cache = {}
    kl_cyc_cache = {}

    results = {}
    expected_klbranches = {f"klbranch{j}" for j in range(len(kab))}
    seen_klstep = False
    prior_kl_bound = hdr["start_cap"]
    total_multipliers = 0

    for entry in identities:
        require(isinstance(entry, dict), "identity must be object")
        tag = get_req(entry, "id", "identity")
        mode = get_req(entry, "mode", f"{tag}")
        require(isinstance(tag, str) and tag not in results, f"Duplicate or invalid id: {tag}")
        bound = parse_rat(get_req(entry, "bound", f"{tag}"), f"{tag}.bound")
        require(bound > 0, f"{tag}: bound must be strictly positive")

        if tag.startswith("klbranch"):
            require(not seen_klstep, f"{tag}: klbranch after klstep (DAG violation)")
            require(mode == "inner", f"{tag}: klbranch must have mode=inner")
            idx = parse_bounded_int(get_req(entry, "target", f"{tag}"), 0, len(kab) - 1, f"{tag}.target")
            require(tag == f"klbranch{idx}", f"{tag}: id/target mismatch")
            require(bound < Fraction(1, 1), f"{tag}: klbranch contraction failed")
            weights = get_req(entry, "weights", f"{tag}")
            require(isinstance(weights, list) and len(weights) > 0, f"{tag}: weights nonempty")
            rvecs = []
            for wp in weights:
                require(isinstance(wp, list) and len(wp) == 2, f"{tag}: weight pair")
                rid = parse_bounded_int(wp[0], 0, n_cat - 1, f"{tag}.row_id")
                rv = inner_cache.get(rid)
                if rv is None:
                    rv = m_inner.row(row_catalog[rid], kl_trial, kab, enforce_policy=True)
                    inner_cache[rid] = rv
                rvecs.append(rv)
            norm = lin((kab[idx][0], XX), (kab[idx][1], SS))
            expected = lin((bound, norm), (-1, GOAL))
            total_multipliers += verify_identity_rows(entry, rvecs, expected)
            results[tag] = bound
        elif tag.startswith("klstep"):
            require(expected_klbranches <= results.keys(), f"{tag}: klstep before all klbranches verified")
            seen_klstep = True
            require(mode == "kl", f"{tag}: klstep must have mode=kl")
            require(get_req(entry, "use_klcurve", f"{tag}") is True, f"{tag}: use_klcurve must be true")
            kl_cap = parse_rat(get_req(entry, "kl_cap", f"{tag}"), f"{tag}.kl_cap")
            require(kl_cap >= prior_kl_bound, f"{tag}: circular kl_cap < prior_bound")
            require(bound < kl_cap, f"{tag}: non-descending klstep bound >= kl_cap")
            scale = kl_cap / kl_trial if kl_cap > kl_trial else Fraction(1, 1)
            sc_curve = kab if scale == Fraction(1, 1) else [(scale * a, scale * b) for a, b in kab]
            m_kl.kl_cap = kl_cap
            weights = get_req(entry, "weights", f"{tag}")
            require(isinstance(weights, list) and len(weights) > 0, f"{tag}: weights nonempty")
            rvecs = []
            for wp in weights:
                require(isinstance(wp, list) and len(wp) == 2, f"{tag}: weight pair")
                rid = parse_bounded_int(wp[0], 0, n_cat - 1, f"{tag}.row_id")
                row_spec = row_catalog[rid]
                require(isinstance(row_spec, list) and len(row_spec) >= 1 and isinstance(row_spec[0], str), f"{tag}: row_spec")
                rtag = row_spec[0]
                if rtag == "cyc":
                    ck = (rid, scale)
                    rv = kl_cyc_cache.get(ck)
                    if rv is None:
                        rv = m_kl.row(row_spec, Fraction(0, 1), sc_curve, enforce_policy=True)
                        kl_cyc_cache[ck] = rv
                elif rtag.startswith("klself_"):
                    rv = m_kl.row(row_spec, Fraction(0, 1), sc_curve, enforce_policy=True)
                else:
                    rv = kl_inv_cache.get(rid)
                    if rv is None:
                        rv = m_kl.row(row_spec, Fraction(0, 1), sc_curve, enforce_policy=True)
                        kl_inv_cache[rid] = rv
                rvecs.append(rv)
            expected = lin((bound, kl_norm), (-1, GOAL))
            total_multipliers += verify_identity_rows(entry, rvecs, expected)
            results[tag] = bound
            prior_kl_bound = bound
        else:
            fail(f"Unknown identity id: {tag}")

    require(expected_klbranches <= results.keys(), "Missing klbranch identities")
    klstep_vals = [v for k, v in results.items() if k.startswith("klstep")]
    require(len(klstep_vals) > 0, "No klstep identities present")

    kl_ratio = max(results[f"klbranch{j}"] for j in range(len(kab)))
    require(kl_ratio < Fraction(1, 1), "KL cyclic bootstrap did not strictly contract")

    exact_ckl = min(klstep_vals)
    exact_c18, rep_ckl, rep_c18 = check_reported_bounds(
        exact_ckl, get_req(cert, "reported", "root"), hdr["sota_main"], hdr["sota_pr1100"], hdr["sota_pr1062"]
    )

    return {
        "sota_sha": hdr["sota_sha"],
        "bridge_sha": hdr["bridge_sha"],
        "n_klbranches": len(kab),
        "n_klsteps": len(klstep_vals),
        "n_rows": n_cat,
        "total_multipliers": total_multipliers,
        "kl_ratio": kl_ratio,
        "exact_ckl": exact_ckl,
        "exact_c18": exact_c18,
        "rep_ckl": rep_ckl,
        "rep_c18": rep_c18,
        "sota_main": hdr["sota_main"],
        "sota_pr1100": hdr["sota_pr1100"],
        "sota_pr1062": hdr["sota_pr1062"],
        "gain_main": hdr["sota_main"] - rep_c18,
        "gain_pr1100": hdr["sota_pr1100"] - rep_c18,
        "gain_pr1062": hdr["sota_pr1062"] - rep_c18,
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
    expect_reject("NC-01_float_literal", lambda: strict_json_loads('{"x": 4.98587705}'))
    expect_reject("NC-02_sci_notation", lambda: strict_json_loads('{"x": 4.98e0}'))
    expect_reject("NC-03_nan_token", lambda: strict_json_loads('{"x": NaN}'))
    expect_reject("NC-04_nested_dup_key", lambda: strict_json_loads('{"a": {"k": 1, "k": 2}}'))
    expect_reject("NC-05_invalid_unicode", lambda: strict_json_loads('{"s": "\\uZZZZ"}'))
    expect_reject("NC-06_lone_surrogate", lambda: strict_json_loads('{"s": "\\uD800"}'))
    expect_reject("NC-07_non_ascii_digit", lambda: parse_rat("\u0661/2", "nc07"))
    expect_reject("NC-08_superscript_digit", lambda: parse_rat("\u00b2/3", "nc08"))

    # Shallow top-level copies avoid duplicating 170 MB identities!
    c = dict(base_cert); c["unconditional"] = True
    expect_reject("NC-09_forged_unconditional_true", lambda: verify_cert_obj(c, header_only=True))

    c = dict(base_cert); c["sota_reference"] = dict(base_cert["sota_reference"]); c["sota_reference"]["live_pr1062_sota_ub"] = "5/1"
    expect_reject("NC-10_forged_sota_pin", lambda: verify_cert_obj(c, header_only=True))

    c = dict(base_cert); c["upstream_bridge"] = dict(base_cert["upstream_bridge"]); c["upstream_bridge"]["upstream_license"] = "Apache-2.0"
    expect_reject("NC-11_forged_upstream_bridge", lambda: verify_cert_obj(c, header_only=True))

    c = dict(base_cert); c["elementary_start"] = "15/1"
    expect_reject("NC-12_forged_elementary_start", lambda: verify_cert_obj(c, header_only=True))

    kab = [(parse_rat(p[0], "a"), parse_rat(p[1], "b")) for p in base_cert["kl_curve"]]
    kl_trial = parse_rat(base_cert["kl_trial"], "kl_trial")
    row_cat = base_cert["row_catalog"]
    br0 = next(e for e in base_cert["identities"] if e["id"] == "klbranch0")
    st0 = next(e for e in base_cert["identities"] if e["id"] == "klstep0")
    st1 = next(e for e in base_cert["identities"] if e["id"] == "klstep1")

    def check_single_klstep(entry, extra_rows=None, prior_cap=ELEMENTARY_START, unscaled=False):
        kl_cap = parse_rat(entry["kl_cap"], "kl_cap")
        bound = parse_rat(entry["bound"], "bound")
        require(kl_cap >= prior_cap, "circular kl_cap")
        require(bound < kl_cap, "non-descending klstep")
        scale = Fraction(1, 1) if unscaled else (kl_cap / kl_trial if kl_cap > kl_trial else Fraction(1, 1))
        sc_curve = [(scale * a, scale * b) for a, b in kab]
        m = Diagram("kl")
        m.kl_cap = kl_cap
        rvecs = []
        for wp in entry["weights"]:
            rspec = row_cat[wp[0]] if isinstance(wp[0], int) else wp[0]
            rvecs.append(m.row(rspec, Fraction(0, 1), sc_curve, enforce_policy=True))
        if extra_rows:
            for rspec in extra_rows:
                rvecs.append(m.row(rspec, Fraction(0, 1), sc_curve, enforce_policy=True))
        verify_identity_rows(entry, rvecs, lin((bound, m.primary()), (-1, GOAL)))

    def check_single_klbranch(entry):
        idx = entry["target"]
        bound = parse_rat(entry["bound"], "bound")
        require(bound < Fraction(1, 1), "non-contracting klbranch")
        m = Diagram("inner")
        rvecs = [m.row(row_cat[wp[0]], kl_trial, kab, enforce_policy=True) for wp in entry["weights"]]
        norm = lin((kab[idx][0], XX), (kab[idx][1], SS))
        verify_identity_rows(entry, rvecs, lin((bound, norm), (-1, GOAL)))

    e = copy.deepcopy(st0); e["weights"][0][1] = str(int(e["weights"][0][1]) + 1)
    expect_reject("NC-13_perturb_multiplier_plus1", lambda: check_single_klstep(e))

    e = copy.deepcopy(st0); e["weights"][0][1] = "0"
    expect_reject("NC-14_zero_multiplier", lambda: check_single_klstep(e))

    e = copy.deepcopy(st0); e["weights"].append([["klplus", [[], 1]], "1"])
    expect_reject("NC-15_inject_klplus_uniform_leak", lambda: check_single_klstep(e))

    e = copy.deepcopy(st0); e["weights"].append([["general", [[], 1], [[], 2]], "1"])
    expect_reject("NC-16_inject_general_row", lambda: check_single_klstep(e))

    e = copy.deepcopy(st0); e["weights"].append([["klself_match", [[], 1], [[], 1]], "1"])
    expect_reject("NC-17_trivial_match_tautology", lambda: check_single_klstep(e))

    e = copy.deepcopy(st1)
    b0 = parse_rat(st0["bound"], "b0")
    c_bad = b0 - Fraction(1, 1000)
    e["kl_cap"] = f"{c_bad.numerator}/{c_bad.denominator}"
    expect_reject("NC-18_circular_kl_cap", lambda: check_single_klstep(e, prior_cap=b0))

    e = copy.deepcopy(br0); e["bound"] = "1/1"
    expect_reject("NC-19_non_contracting_klbranch", lambda: check_single_klbranch(e))

    e = copy.deepcopy(st0)
    expect_reject("NC-20_unscaled_kl_curve", lambda: check_single_klstep(e, unscaled=True))

    # NC-21: DAG violation (klstep0 before klbranch0)
    c = dict(base_cert); c["identities"] = [st0, br0] + [br0] * len(kab)
    expect_reject("NC-21_dag_klstep_before_klbranch", lambda: verify_cert_obj(c))

    # NC-22: Dishonest downward rounding (reported.cover < exact_c18)
    low_ckl = res["exact_ckl"] - Fraction(1, 10**9)
    low_c18 = Fraction(1, 1) + low_ckl
    bad_rep = {
        "universal_kl": f"{low_ckl.numerator}/{low_ckl.denominator}",
        "cover": f"{low_c18.numerator}/{low_c18.denominator}",
    }
    expect_reject(
        "NC-22_dishonest_downward_rounding",
        lambda: check_reported_bounds(res["exact_ckl"], bad_rep, res["sota_main"], res["sota_pr1100"], res["sota_pr1062"]),
    )

    return 22


def main() -> int:
    cert_path = Path(sys.argv[1]) if len(sys.argv) >= 2 else Path(__file__).resolve().parent / "c18a_ub_cert.json"
    try:
        sha256_self_test()
        cert_sha = sha256_file(cert_path)
        text = cert_path.read_bytes().decode("utf-8")
        cert = strict_json_loads(text)
        del text
        res = verify_cert_obj(cert)
        nc_passed = run_negative_controls(cert, res)

        print("C_18a UB INDEPENDENT VERIFICATION")
        print(f"CERT_SHA256: {cert_sha}")
        print(f"SOTA_PIN_SHA256: {res['sota_sha']}")
        print(f"BRIDGE_PIN_SHA256: {res['bridge_sha']}")
        print("UNCONDITIONAL: false")
        print(f"IDENTITIES: {res['n_klbranches'] + res['n_klsteps']} ({res['n_klbranches']} klbranch + {res['n_klsteps']} klstep, catalog={res['n_rows']}, mults={res['total_multipliers']})")
        print(f"KL_BRANCH_MAX_RATIO_DEC12: {format_decimal_trunc(res['kl_ratio'], 12)}")
        print(f"EXACT_CKL_DEC12: {format_decimal_trunc(res['exact_ckl'], 12)}")
        print(f"EXACT_C18_DEC12: {format_decimal_trunc(res['exact_c18'], 12)}")
        print(f"CLAIMED_CKL: {res['rep_ckl'].numerator}/{res['rep_ckl'].denominator}")
        print(f"CLAIMED_UB: {res['rep_c18'].numerator}/{res['rep_c18'].denominator}")
        print(f"CLAIMED_UB_DEC12: {format_decimal_trunc(res['rep_c18'], 12)}")
        print(f"SOTA_MAIN_UB: {res['sota_main'].numerator}/{res['sota_main'].denominator}")
        print(f"SOTA_PR1100_UB: {res['sota_pr1100'].numerator}/{res['sota_pr1100'].denominator}")
        print(f"SOTA_PR1062_UB: {res['sota_pr1062'].numerator}/{res['sota_pr1062'].denominator}")
        print(f"GAIN_VS_MAIN: {res['gain_main'].numerator}/{res['gain_main'].denominator}")
        print(f"GAIN_VS_PR1100: {res['gain_pr1100'].numerator}/{res['gain_pr1100'].denominator}")
        print(f"GAIN_VS_PR1062: {res['gain_pr1062'].numerator}/{res['gain_pr1062'].denominator}")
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
