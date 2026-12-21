#!/usr/bin/env python3
"""Independent zero-float verifier (Engine 1: pure Python 3 stdlib) for WR #76 (C_31b UB).

Certifies C_31b < 6774429586908987/10^16 = 0.6774429586908987 (strictly improving [NW2026-31b]'s
exact base bound 2*log(4z)/log(lambda) = 0.677442958696998984... by >= 6.100284e-12, and live
PR #1097 677442958690899/10^15 by 3e-16) via four-letter zero-gap-modification run-shortening
KL redistribution on S**^{red}_{7,7}.
Conditional on [NW2026-31b] certified positive integer witness s2r_7_7_z1617_witness.u32 (MIT).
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

PINNED_UPSTREAM_NW2026_SHA256 = "8e7b1789f4f2588118439361a6788fb79d307c7bc7d30d4dafe7120e4e010506"
PINNED_WITNESS_FILE_SHA256 = "b301b4994d0286dd05ed1bf75008d9fe22c94e0b2c750011d7b9a7ab9b77dd85"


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


def require_str(val, label: str) -> str:
    if not isinstance(val, str):
        fail(f"{label}: expected JSON string")
    return val


def require_bool(val, label: str) -> bool:
    if not isinstance(val, bool):
        fail(f"{label}: expected JSON boolean")
    return val


# ---------------------------------------------------------------------------
# Exact Zero-Float atanh Logarithm Enclosure
# ---------------------------------------------------------------------------
def log_iv(x: Fraction, n_terms: int):
    if x <= 0:
        fail("log_iv requires x > 0")
    v = (x - 1) / (x + 1)
    v2 = v * v
    s = Fraction(0, 1)
    vp = v
    for j in range(n_terms):
        s += (2 * vp) / (2 * j + 1)
        vp *= v2
    av = -vp if vp < 0 else vp
    rem = (2 * av) / ((2 * n_terms + 1) * (1 - v2))
    return s - rem, s + rem


def format_decimal_trunc(f: Fraction, digits: int) -> str:
    if f < 0:
        fail("format_decimal_trunc expects nonnegative fraction")
    scale = 10 ** digits
    scaled = (f.numerator * scale) // f.denominator
    return f"{scaled // scale}.{scaled % scale:0{digits}d}"


# ---------------------------------------------------------------------------
# Deterministic Zero-Float S**_{h,h} Covering Lemma Audit (Operations 1 & 2)
# ---------------------------------------------------------------------------
def dp_extend_row(y, dy, h: int, d: int):
    base = [0] * (h + 1)
    for s in range(h - 1, -1, -1):
        base[s] = base[s + 1] - dy[s]
    out = [0] * (h + 1)
    out[0] = base[0]
    for s in range(1, h + 1):
        if y[s - 1] == d:
            out[s] = base[s - 1] + 1
        else:
            out[s] = base[s] if base[s] >= out[s - 1] else out[s - 1]
    return out


def dp_extend_col(x, dx, h: int, d: int):
    base = [0] * (h + 1)
    for r in range(h - 1, -1, -1):
        base[r] = base[r + 1] - dx[r]
    out = [0] * (h + 1)
    out[0] = base[0]
    for r in range(1, h + 1):
        if x[r - 1] == d:
            out[r] = base[r - 1] + 1
        else:
            out[r] = base[r] if base[r] >= out[r - 1] else out[r - 1]
    return out


def s2_apply_closure(x, y, dx, dy, vm: int, um: int, h: int):
    rf = 0
    cf = 0
    for d in range(4):
        rr = dp_extend_row(y, dy, h, d)
        if rr[h] >= 1:
            rf |= (1 << d)
        cc = dp_extend_col(x, dx, h, d)
        if cc[h] >= 1:
            cf |= (1 << d)
    vm2 = vm | rf
    um2 = (um | cf) if um != 0 else 0
    if (vm2 | um2 | cf) == 0x0F:
        return None
    return (x, y, dx, dy, vm2, um2)


def s2_step(state, kind: int, ch: int, h: int):
    # kind: 0 = DOWN(ch), 1 = RIGHT(ch), 2 = DIAG(ch)
    x, y, dx, dy, vm, um = state
    rows = [dp_extend_row(y, dy, h, d) for d in range(4)]
    cols = [dp_extend_col(x, dx, h, d) for d in range(4)]
    rf = 0
    cf = 0
    for d in range(4):
        if rows[d][h] >= 1:
            rf |= (1 << d)
        if cols[d][h] >= 1:
            cf |= (1 << d)
    v_eff = vm | rf
    bit = 1 << ch
    if kind == 0:
        if (v_eff & bit) or rows[ch][h] != 0:
            return None
        nx = x[1:] + [ch]
        ndx = dx[1:] + [0]
        ndy = [rows[ch][s] - rows[ch][s - 1] for s in range(1, h + 1)]
        return s2_apply_closure(nx, list(y), ndx, ndy, v_eff, um | cf | bit, h)
    if kind == 1:
        if um != 0 or cols[ch][h] != 0 or cols[ch][h - 1] >= 0:
            return None
        ny = y[1:] + [ch]
        ndy = dy[1:] + [0]
        ndx = [cols[ch][r] - cols[ch][r - 1] for r in range(1, h + 1)]
        return s2_apply_closure(list(x), ny, ndx, ndy, v_eff | bit, 0, h)
    if kind == 2:
        if ((v_eff | um | cf) & bit) or rows[ch][h] != 0 or cols[ch][h] != 0:
            return None
        nx = x[1:] + [ch]
        ny = y[1:] + [ch]
        ndx = [cols[ch][r] - cols[ch][r - 1] for r in range(2, h + 1)] + [1]
        ndy = [rows[ch][s] - rows[ch][s - 1] for s in range(2, h + 1)] + [1]
        return s2_apply_closure(nx, ny, ndx, ndy, 0, 0, h)
    return None


def canonical_path_segments(X, Y, h: int):
    # Returns list of segments (rights_list, downs_list, diag_char) for prefix-padded (0^h X, 0^h Y)
    Xt = [0] * h + X
    Yt = [0] * h + Y
    nx = len(Xt)
    ny = len(Yt)
    F = [[0] * (ny + 1) for _ in range(nx + 1)]
    for i in range(1, nx + 1):
        xi = Xt[i - 1]
        Fi = F[i]
        Fprev = F[i - 1]
        for j in range(1, ny + 1):
            if xi == Yt[j - 1]:
                Fi[j] = Fprev[j - 1] + 1
            else:
                a = Fprev[j]
                b = Fi[j - 1]
                Fi[j] = a if a >= b else b
    i = nx
    j = ny
    while i > h and F[i - 1][j] == F[i][j]:
        i -= 1
    while j > h and F[i][j - 1] == F[i][j]:
        j -= 1
    steps_rev = []
    while i > h and j > h:
        if F[i - 1][j] == F[i][j]:
            steps_rev.append((0, Xt[i - 1]))
            i -= 1
        elif F[i][j - 1] == F[i][j]:
            steps_rev.append((1, Yt[j - 1]))
            j -= 1
        else:
            steps_rev.append((2, Xt[i - 1]))
            i -= 1
            j -= 1
    while i > h:
        steps_rev.append((0, Xt[i - 1]))
        i -= 1
    while j > h:
        steps_rev.append((1, Yt[j - 1]))
        j -= 1
    steps_rev.reverse()
    # Partition into segments ending at DIAG
    segs = []
    rights = []
    downs = []
    for kind, ch in steps_rev:
        if kind == 1:
            rights.append(ch)
        elif kind == 0:
            downs.append(ch)
        else:
            segs.append((rights, downs, ch))
            rights = []
            downs = []
    return segs


def check_s2_path(segs, h: int) -> bool:
    st = ([0] * h, [0] * h, [1] * h, [1] * h, 0, 0)
    for rights, downs, dc in segs:
        for ch in rights:
            st = s2_step(st, 1, ch, h)
            if st is None:
                return False
        for ch in downs:
            st = s2_step(st, 0, ch, h)
            if st is None:
                return False
        st = s2_step(st, 2, dc, h)
        if st is None:
            return False
    return True


def run_covering_audit(h: int, n_trials: int, seed_init: int):
    # Deterministic LCG (zero random module, identical across Python & Julia)
    rng = seed_init
    b_min = 2 * h - 1
    n_len = 2 * h + 22
    op1_hits = 0
    op2_hits = 0
    kdiv1_hits = 0

    for tr in range(n_trials):
        X = []
        Y = []
        for _ in range(n_len):
            rng = (rng * 1103515245 + 12345) & 0x7FFFFFFF
            X.append((rng >> 16) & 3)
            rng = (rng * 1103515245 + 12345) & 0x7FFFFFFF
            Y.append((rng >> 16) & 3)

        # Inject structured runs to guarantee Operation 1, Operation 2, and forced k_div = 1 hits
        c_run = (tr % 3) + 1
        pos_x = 3 + (tr % 3)
        pos_y = 3 + ((tr // 3) % 3)
        run_len = b_min + 2 + (tr % 3)
        if tr % 2 == 0:
            # Forced zero-gap match run (triggers k_div = 1 when shortened to p' = 2h - 1!)
            for t in range(run_len):
                if pos_x + t < n_len:
                    X[pos_x + t] = c_run
                if pos_y + t < n_len:
                    Y[pos_y + t] = c_run
        else:
            # Mixed match + skip run (triggers both Op 2 and Op 1)
            for t in range(run_len):
                if pos_x + t < n_len:
                    X[pos_x + t] = c_run
            for t in range(b_min + 1):
                if pos_y + t < n_len:
                    Y[pos_y + t] = c_run
            # Insert a non-c gap letter in Y inside the run
            if pos_y + h + 1 < n_len:
                Y[pos_y + h + 1] = (c_run + 1) & 3

        segs = canonical_path_segments(X, Y, h)
        if not check_s2_path(segs, h):
            fail(f"Covering audit h={h} trial={tr}: base canonical path rejected")

        # Locate maximal DIAG(c) runs and apply Operation 2 (match shortening to b_min)
        # and Operation 1 (skip shortening of trailing DOWN(c) steps)
        new_segs = []
        idx = 0
        m = len(segs)
        while idx < m:
            r0, d0, c0 = segs[idx]
            j = idx + 1
            while j < m and segs[j][2] == c0 and len(segs[j][1]) == 0:
                j += 1
            p = j - idx
            if p >= b_min + 1:
                w = p - b_min
                # Delete segments idx + h .. idx + h + w - 1
                retained_tail = segs[idx + h + w : j]
                all_empty_right = True
                for rs, ds, dc in retained_tail:
                    if len(rs) != 0:
                        all_empty_right = False
                if all_empty_right:
                    kdiv1_hits += 1
                op2_hits += 1
                for k_i in range(idx, idx + h):
                    new_segs.append(segs[k_i])
                for seg in retained_tail:
                    new_segs.append(seg)
            else:
                for k_i in range(idx, j):
                    new_segs.append(segs[k_i])
            # Apply Operation 1 if next segment starts with consecutive DOWN(c0)
            if j < m:
                rn, dn, cn = segs[j]
                lead = 0
                while lead < len(dn) and dn[lead] == c0:
                    lead += 1
                if lead >= 2:
                    # Delete 1 leading DOWN(c0) step
                    segs[j] = (rn, dn[1:], cn)
                    op1_hits += 1
            idx = j

        if not check_s2_path(new_segs, h):
            fail(f"Covering audit h={h} trial={tr}: shortened path rejected")

    return op1_hits, op2_hits, kdiv1_hits


def verify_cert_obj(cert, run_audit: bool) -> dict:
    root = require_dict(cert, "root")
    if require_str(root.get("schema_version"), "schema_version") != "c31b_ub_cert_v1":
        fail("schema_version mismatch")
    if require_str(root.get("constant_id"), "constant_id") != "31b":
        fail("constant_id mismatch")
    if require_str(root.get("bound_type"), "bound_type") != "upper":
        fail("bound_type mismatch")
    if require_bool(root.get("unconditional"), "unconditional") is not False:
        fail("unconditional must be false for C_31b (depends on pinned [NW2026-31b] witness)")

    # 1. Verify hardcoded canonical SHA-256 pin of [NW2026-31b] witness metadata
    up = require_dict(root.get("upstream_nw2026"), "upstream_nw2026")
    up_sha_claimed = require_str(root.get("upstream_nw2026_sha256"), "upstream_nw2026_sha256")
    up_sha_actual = hashlib.sha256(canonical_json_str(up).encode("utf-8")).hexdigest()
    if up_sha_claimed != PINNED_UPSTREAM_NW2026_SHA256:
        fail("upstream_nw2026_sha256 does not match hardcoded pin")
    if up_sha_actual != PINNED_UPSTREAM_NW2026_SHA256:
        fail("upstream_nw2026 canonical SHA-256 mismatch")
    if require_str(up.get("witness_sha256"), "witness_sha256") != PINNED_WITNESS_FILE_SHA256:
        fail("witness_sha256 does not match pinned s2r_7_7_z1617_witness.u32 digest")
    if require_str(up.get("license"), "license") != "MIT":
        fail("upstream license must be MIT")

    h_up = parse_bounded_int(up.get("h"), 1, 20, "up.h")
    n_states = parse_bounded_int(up.get("n_states"), 1, 10**12, "up.n_states")
    z = parse_rat(up.get("z"), "up.z")
    lam = parse_rat(up.get("lambda"), "up.lambda")

    # 2. Parse redistribution parameters and verify structural relations
    rp = require_dict(root.get("redistribution_parameters"), "redistribution_parameters")
    alpha = parse_bounded_int(rp.get("alphabet_size"), 4, 4, "alphabet_size")
    h = parse_bounded_int(rp.get("h"), 1, 20, "h")
    b = parse_bounded_int(rp.get("b"), 1, 40, "b")
    a = parse_bounded_int(rp.get("a"), 1, 20, "a")
    k = parse_bounded_int(rp.get("k"), 1, 60, "k")
    n_log = parse_bounded_int(rp.get("log_atanh_terms"), 40, 200, "log_atanh_terms")
    n_ser = parse_bounded_int(rp.get("series_terms"), 60, 400, "series_terms")
    n_z0 = parse_bounded_int(rp.get("z0_tail_terms"), 20, 200, "z0_tail_terms")
    slice_max_t = parse_bounded_int(rp.get("slice_check_max_t"), 5, 50, "slice_check_max_t")
    claimed_ub = parse_rat(rp.get("claimed_ub"), "claimed_ub")
    sota_disp = parse_rat(rp.get("sota_displayed_ub"), "sota_displayed_ub")

    if h != h_up or alpha != 4:
        fail("h mismatch with upstream automaton or invalid alphabet_size")
    if b != 2 * h - 1:
        fail("b must equal 2*h - 1 (zero-gap match shortening threshold)")
    if k != b + a - 1:
        fail("k must equal b + a - 1")

    # 3. Verify exact rational KL redistribution inequalities
    one = Fraction(1, 1)
    quarter = Fraction(1, 4)
    if not (0 < z < quarter and 0 < lam < one and 3 * z < one):
        fail("Invalid base (z, lambda) domain")
    r = (z * z) / (lam * (one - 3 * z))
    if not (z < r < quarter):
        fail("Precondition failed: z < r < 1/4")
    q = z / r
    theta = q ** a
    if not (0 < q < one and 0 < theta < one):
        fail("Precondition failed: 0 < q, theta < 1")
    H = one / (one - r) - theta / (one - z)
    if not (H > 0):
        fail("Precondition failed: H > 0")
    if r * q != z:
        fail("Identity r * q == z failed")

    # Verify g_0 < 1 < g_1 < g_2 and exact slice-mass identity for t = 0..slice_max_t
    P_prev = Fraction(3, 4)
    Q_prev = (one - theta) / H
    g0 = P_prev / Q_prev
    g1 = Fraction(3, 16) / (r * (one - theta * q) / H)
    g2 = Fraction(3, 64) / ((r * r) * (one - theta * q * q) / H)
    if not (g0 < one < g1 < g2):
        fail("Precondition failed: g0 < 1 < g1 < g2")
    # Also verify algebraic monotonicity: since 4r < 1 and (1 - theta*q^t)/(1 - theta*q^{t+1}) is increasing
    # and g1/g0 > 1, we have g_{t+1}/g_t > 1 for all t >= 0 and g_{t+1}/g_t < 1/(4r)
    if not (g1 / g0 < one / (4 * r)):
        fail("Ratio bound g1/g0 < 1/(4r) failed")

    # Check exact slice-mass identity sum_{d+s = a-1+t} r^d z^s == (r^{a-1} H / (1 - q)) Q_t
    r_am1 = r ** (a - 1)
    scale_slice = (r_am1 * H) / (one - q)
    for t in range(slice_max_t + 1):
        m_deg = a - 1 + t
        lhs = Fraction(0, 1)
        for s in range(m_deg + 1):
            lhs += (r ** (m_deg - s)) * (z ** s)
        Qt = (r ** t) * (one - theta * (q ** t)) / H
        rhs = scale_slice * Qt
        if lhs != rhs:
            fail(f"Slice-mass identity failed at t={t}")

    # Direct zero-float rational proof that Z(0) = sum_{t >= 0} z^t (g_t - 1) < 0
    # z^t * g_t = (3*H/4) * (q/4)^t / (1 - theta * q^t)
    z0_partial = Fraction(0, 1)
    q_over_4 = q / 4
    q_pow = one
    q4_pow = one
    for t in range(n_z0):
        z0_partial += (Fraction(3, 4) * H * q4_pow) / (one - theta * q_pow)
        q_pow *= q
        q4_pow *= q_over_4
    z0_tail_ub = (Fraction(3, 4) * H * q4_pow) / ((one - theta * q_pow) * (one - q_over_4))
    z0_ub = z0_partial + z0_tail_ub - one / (one - z)
    if not (z0_ub < 0):
        fail("Direct quantile-matching tail condition Z(0) < 0 failed")

    # 4. Exact zero-float atanh logarithm enclosures and geometric tail bound
    l4z_lo, l4z_hi = log_iv(4 * z, n_log)
    llam_lo, llam_hi = log_iv(lam, n_log)
    l3h4_lo, l3h4_hi = log_iv(Fraction(3, 4) * H, n_log)
    l4r_lo, l4r_hi = log_iv(4 * r, n_log)

    if not (l4z_hi < 0 and llam_hi < 0):
        fail("Expected log(4z) < 0 and log(lambda) < 0")

    ser_lo = Fraction(0, 1)
    th_d = theta
    q_d = q
    for d in range(1, n_ser + 1):
        ser_lo += (Fraction(3, 1) * th_d) / (d * (4 - q_d))
        th_d *= theta
        q_d *= q
    # Since 0 < q < 1 => 4 - q^d > 3 => 3 / (4 - q^d) < 1
    ser_tail_ub = th_d / ((n_ser + 1) * (one - theta))
    ser_hi = ser_lo + ser_tail_ub

    delta_lo = l3h4_lo - Fraction(1, 3) * l4r_hi + ser_lo
    delta_hi = l3h4_hi - Fraction(1, 3) * l4r_lo + ser_hi
    if not (delta_lo > 0):
        fail("Certified KL divergence Delta_lo <= 0")

    # Exact base [NW2026-31b] enclosure: 2*log(4z)/log(lambda)
    base_lo = (2 * l4z_hi) / llam_lo
    base_hi = (2 * l4z_lo) / llam_hi

    # Exact new bound enclosure: (2*log(4z) + 3*4^{-k}*Delta)/log(lambda)
    w_kl = Fraction(3, 4 ** k)
    num_lo = 2 * l4z_lo + w_kl * delta_lo
    num_hi = 2 * l4z_hi + w_kl * delta_hi
    if not (num_hi < 0):
        fail("Expected negative numerator 2*log(4z) + w_kl*Delta < 0")
    new_lo = num_hi / llam_lo
    new_hi = num_lo / llam_hi

    if not (new_hi < claimed_ub):
        fail("Certified new_hi >= claimed_ub")
    if not (claimed_ub < base_lo):
        fail("claimed_ub does not strictly improve [NW2026-31b] exact lower bracket")
    if not (base_hi < sota_disp):
        fail("Base NW bound calibration mismatch with displayed SOTA")

    # 5. Cross-check derived_witness consistency
    dw = require_dict(root.get("derived_witness"), "derived_witness")
    if parse_rat(dw.get("r"), "dw.r") != r:
        fail("derived_witness.r mismatch")
    if parse_rat(dw.get("q"), "dw.q") != q:
        fail("derived_witness.q mismatch")
    if parse_rat(dw.get("theta"), "dw.theta") != theta:
        fail("derived_witness.theta mismatch")
    if parse_rat(dw.get("H"), "dw.H") != H:
        fail("derived_witness.H mismatch")
    if parse_rat(dw.get("g0"), "dw.g0") != g0:
        fail("derived_witness.g0 mismatch")
    if parse_rat(dw.get("g1"), "dw.g1") != g1:
        fail("derived_witness.g1 mismatch")

    audit_stats = (0, 0, 0, 0, 0, 0)
    if run_audit:
        o1_3, o2_3, k1_3 = run_covering_audit(3, 40, 314159)
        o1_7, o2_7, k1_7 = run_covering_audit(7, 40, 271828)
        if o1_3 <= 0 or o2_3 <= 0 or k1_3 <= 0 or o1_7 <= 0 or o2_7 <= 0 or k1_7 <= 0:
            fail("Covering audit failed to trigger all Operation 1, Operation 2, and k_div=1 branches")
        audit_stats = (o1_3, o2_3, k1_3, o1_7, o2_7, k1_7)

    return {
        "up_sha": up_sha_actual,
        "n_states": n_states,
        "delta_lo": delta_lo,
        "delta_hi": delta_hi,
        "base_lo": base_lo,
        "base_hi": base_hi,
        "new_lo": new_lo,
        "new_hi": new_hi,
        "claimed_ub": claimed_ub,
        "sota_disp": sota_disp,
        "gain_vs_exact_base": base_lo - claimed_ub,
        "audit_stats": audit_stats,
    }


def expect_reject(name: str, fn) -> None:
    try:
        fn()
    except VerificationError:
        return
    fail(f"Negative control {name} FAILED TO REJECT")


def run_negative_controls(base_cert: dict) -> int:
    # NC-01..NC-08: Strict JSON parser exploits
    expect_reject("NC-01_float_literal", lambda: strict_json_loads('{"x": 0.67744}'))
    expect_reject("NC-02_sci_notation", lambda: strict_json_loads('{"x": 1E-5}'))
    expect_reject("NC-03_nan_token", lambda: strict_json_loads('{"x": NaN}'))
    expect_reject("NC-04_nested_dup_key", lambda: strict_json_loads('{"a": {"k": 1, "k": 2}}'))
    expect_reject("NC-05_invalid_unicode", lambda: strict_json_loads('{"s": "\\uZZZZ"}'))
    expect_reject("NC-06_lone_surrogate", lambda: strict_json_loads('{"s": "\\uD800"}'))
    expect_reject("NC-07_non_ascii_digit", lambda: parse_rat("\u0661/2", "nc07"))
    expect_reject("NC-08_superscript_digit", lambda: parse_rat("\u00b2/3", "nc08"))

    # NC-09: Claim unconditional=true on conditional witness
    c = copy.deepcopy(base_cert)
    c["unconditional"] = True
    expect_reject("NC-09_unconditional_lie", lambda: verify_cert_obj(c, False))

    # NC-10: Forge upstream witness SHA-256
    c = copy.deepcopy(base_cert)
    c["upstream_nw2026"]["witness_sha256"] = "0" * 64
    expect_reject("NC-10_forged_witness_pin", lambda: verify_cert_obj(c, False))

    # NC-11: Forge upstream z without updating pin
    c = copy.deepcopy(base_cert)
    c["upstream_nw2026"]["z"] = "1618/10000"
    expect_reject("NC-11_forged_upstream_z", lambda: verify_cert_obj(c, False))

    # NC-12: Invalid a = 2 (breaks g0 < 1)
    c = copy.deepcopy(base_cert)
    c["redistribution_parameters"]["a"] = 2
    c["redistribution_parameters"]["k"] = 14
    expect_reject("NC-12_a_eq_2_g0_fail", lambda: verify_cert_obj(c, False))

    # NC-13: Invalid b = 12 (violates b == 2h - 1)
    c = copy.deepcopy(base_cert)
    c["redistribution_parameters"]["b"] = 12
    c["redistribution_parameters"]["k"] = 14
    expect_reject("NC-13_b_lt_2h_minus_1", lambda: verify_cert_obj(c, False))

    # NC-14: Invalid k != b + a - 1
    c = copy.deepcopy(base_cert)
    c["redistribution_parameters"]["k"] = 14
    expect_reject("NC-14_k_mismatch", lambda: verify_cert_obj(c, False))

    # NC-15: Unjustified claimed_ub below certified new_hi
    c = copy.deepcopy(base_cert)
    c["redistribution_parameters"]["claimed_ub"] = "677442958690898/1000000000000000"
    expect_reject("NC-15_unjustified_ub", lambda: verify_cert_obj(c, False))

    # NC-16: Claimed UB >= NW2026 exact base (no gain)
    c = copy.deepcopy(base_cert)
    c["redistribution_parameters"]["claimed_ub"] = "677442958697/1000000000000"
    expect_reject("NC-16_no_gain_vs_nw", lambda: verify_cert_obj(c, False))

    # NC-17: Raw int where rational string required
    c = copy.deepcopy(base_cert)
    c["redistribution_parameters"]["claimed_ub"] = 1
    expect_reject("NC-17_raw_int_rat", lambda: verify_cert_obj(c, False))

    # NC-18: Out-of-bounds integer narrowing attack
    c = copy.deepcopy(base_cert)
    c["redistribution_parameters"]["h"] = 10**40
    expect_reject("NC-18_huge_int_bounds", lambda: verify_cert_obj(c, False))

    return 18


def main() -> int:
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else (Path(__file__).resolve().parent / "c31b_ub_cert.json")
    try:
        raw_bytes = cert_path.read_bytes()
        cert_sha = hashlib.sha256(raw_bytes).hexdigest()
        cert = strict_json_loads(raw_bytes.decode("utf-8"))
        res = verify_cert_obj(cert, run_audit=True)
        nc_passed = run_negative_controls(cert)
    except (VerificationError, UnicodeDecodeError, OSError) as exc:
        print(f"REJECTED: {exc}")
        return 1

    o1_3, o2_3, k1_3, o1_7, o2_7, k1_7 = res["audit_stats"]
    print("C_31b UB INDEPENDENT VERIFICATION")
    print(f"CERT_SHA256: {cert_sha}")
    print(f"UPSTREAM_PIN_SHA256: {res['up_sha']}")
    print("UNCONDITIONAL: false")
    print(f"COVERING_AUDIT_H3: op1={o1_3} op2={o2_3} kdiv1={k1_3} rejections=0")
    print(f"COVERING_AUDIT_H7: op1={o1_7} op2={o2_7} kdiv1={k1_7} rejections=0")
    print(f"DELTA_LO_DEC18: {format_decimal_trunc(res['delta_lo'], 18)}")
    print(f"DELTA_HI_DEC18: {format_decimal_trunc(res['delta_hi'], 18)}")
    print(f"BASE_NW_LO_DEC18: {format_decimal_trunc(res['base_lo'], 18)}")
    print(f"NEW_UB_HI_DEC18: {format_decimal_trunc(res['new_hi'], 18)}")
    print(f"CLAIMED_UB: {res['claimed_ub'].numerator}/{res['claimed_ub'].denominator}")
    print(f"GAIN_VS_EXACT_NW_DEC18: {format_decimal_trunc(res['gain_vs_exact_base'], 18)}")
    print(f"NEGATIVE_CONTROLS: {nc_passed}/{nc_passed} REJECTED")
    print("VERDICT: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
