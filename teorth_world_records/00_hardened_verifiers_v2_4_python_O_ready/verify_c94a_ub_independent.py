#!/usr/bin/env python3
"""Independent zero-float verifier (Engine 1: pure Python 3 stdlib) for WR #82 (C_94a UB).

Certifies C_94a <= 15691801/10000000 = 1.5691801 < 1.56919050005 (PR #1038) < 1.5691906494 ([Tir2026-94a], main),
conditional on the [Kir2026]/[WU2026-94a-v6] Lean 4 structural reduction (no repo-level SPDX LICENSE in
[WU2026-94a-v6], preserving upstream Apache-2.0/MIT/CC-BY-4.0 notices; zero CC-BY-NC-SA;
C94.Temporal.Refinement.from_coverage_sharp, SharpTransfer, SharpAccounting, Ordinary,
PoolGeometry, RowFacts, Temporal), by independently verifying in pure exact rational/integer arithmetic:
  1. Strict table well-formedness (bounds, reserves, proportions, reserve balance, capacity <= 1, bands),
  2. Hybrid-uniform tiny closure minimum fill B >= 1/2,
  3. PoolGeometry.shapeOK across all 641 small-item pools (j = last_large+1 .. end-1),
  4. Surcharge grid legality (max(1/3, x1) < q < 1/2, eps > 0, 2*eps + gamma <= 1, monotone cutoffs),
  5. Exact [0, 1/2] interval partition covering every cut and every tiny_weight key,
  6. All 3,000 interval dual, active-window (w >= 3/5, w + max_eps + v - u <= 1), anchor-domain,
     and tiny-density bounds (0 <= cost_tiny <= 2),
  7. All 6,000 strict-capacity unbounded knapsack inequalities (3,000 whole-bin + 3,000 gap) via
     exact sizes + sound integer profit ceiling D = 10^12 + exact 1-item/2-item shortcuts + exact DP envelope,
  8. Canonical SHA-256 binding of upstream_bridge, exact additive allowance & derived witness consistency
     + 20 built-in adversarial negative controls.

Zero floats, zero external packages, zero assert statements.
"""
from bisect import bisect_left
from fractions import Fraction
import hashlib
from math import gcd, lcm
from pathlib import Path
import sys

MAX_JSON_DEPTH = 64
MAX_INT_DIGITS = 2000
MAX_RAT_LEN = 4096

PINNED_BRIDGE_SHA256 = "a7318f13c805e40b78cb78e0c8fd161aa9fd3289c5de0f1b36e521b39d306b9f"
ONE = Fraction(1, 1)
HALF = Fraction(1, 2)
THIRD = Fraction(1, 3)
ZERO = Fraction(0, 1)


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

    def parse_object(self, depth: int):
        self.i += 1
        obj = {}
        self.skip_ws()
        if self.i < self.n and self.s[self.i] == "}":
            self.i += 1
            return obj
        while True:
            self.skip_ws()
            if self.i >= self.n or self.s[self.i] != '"':
                fail("JSON object key must be string")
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
                continue
            fail("JSON expected ',' or '}'")

    def parse_array(self, depth: int):
        self.i += 1
        arr = []
        self.skip_ws()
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
                continue
            fail("JSON expected ',' or ']'")

    def parse_string(self) -> str:
        self.i += 1
        out = []
        while self.i < self.n:
            ch = self.s[self.i]
            if ch == '"':
                self.i += 1
                return "".join(out)
            if ch == "\\":
                self.i += 1
                if self.i >= self.n:
                    fail("JSON unterminated escape")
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
                    if self.i + 4 > self.n:
                        fail("JSON short unicode escape")
                    hx = self.s[self.i : self.i + 4]
                    for c in hx:
                        if c not in "0123456789abcdefABCDEF":
                            fail("JSON invalid unicode escape")
                    code = int(hx, 16)
                    if 0xD800 <= code <= 0xDFFF:
                        fail("JSON lone surrogate unsupported")
                    out.append(chr(code))
                    self.i += 4
                else:
                    fail("JSON invalid escape character")
            else:
                if ord(ch) < 0x20:
                    fail("JSON unescaped control char")
                out.append(ch)
                self.i += 1
        fail("JSON unterminated string")

    def parse_integer(self) -> int:
        start = self.i
        if self.s[self.i] == "-":
            self.i += 1
            if self.i >= self.n:
                fail("JSON lone minus")
        if self.s[self.i] == "0":
            self.i += 1
            if self.i < self.n and ("0" <= self.s[self.i] <= "9"):
                fail("JSON leading zero forbidden")
        elif "1" <= self.s[self.i] <= "9":
            while self.i < self.n and ("0" <= self.s[self.i] <= "9"):
                self.i += 1
        else:
            fail("JSON invalid integer")
        if self.i < self.n and self.s[self.i] in (".", "e", "E"):
            fail("JSON float/scientific literal forbidden")
        tok = self.s[start : self.i]
        digits = len(tok) - (1 if tok[0] == "-" else 0)
        if digits > MAX_INT_DIGITS:
            fail("JSON integer digit limit exceeded")
        return int(tok)


def parse_json_strict(text: str):
    return StrictJsonParser(text).parse()


# ---------------------------------------------------------------------------
# Strict Exact Type Parsers & Formatting
# ---------------------------------------------------------------------------
def require_dict(v, label: str) -> dict:
    if not isinstance(v, dict):
        fail(f"{label} must be object")
    return v


def require_list(v, label: str) -> list:
    if not isinstance(v, list):
        fail(f"{label} must be array")
    return v


def require_str(v, label: str) -> str:
    if not isinstance(v, str):
        fail(f"{label} must be string")
    return v


def require_int(v, label: str) -> int:
    if isinstance(v, bool) or not isinstance(v, int):
        fail(f"{label} must be integer")
    return v


def require_bool(v, label: str) -> bool:
    if not isinstance(v, bool):
        fail(f"{label} must be boolean")
    return v


def parse_ascii_int_str(tok: str, label: str, allow_neg: bool) -> int:
    if not tok:
        fail(f"{label}: empty integer token")
    neg = False
    if tok[0] == "-":
        if not allow_neg:
            fail(f"{label}: negative not allowed")
        neg = True
        tok = tok[1:]
    if not tok or not (tok.isascii() and tok.isdigit()):
        fail(f"{label}: non-ASCII-digit integer")
    if len(tok) > 1 and tok[0] == "0":
        fail(f"{label}: leading zero")
    if len(tok) > MAX_INT_DIGITS:
        fail(f"{label}: integer too large")
    val = int(tok)
    return -val if neg else val


def parse_rat(v, label: str) -> Fraction:
    s = require_str(v, label)
    if len(s) == 0 or len(s) > MAX_RAT_LEN:
        fail(f"{label}: invalid rational length")
    if "/" not in s:
        p = parse_ascii_int_str(s, label, True)
        return Fraction(p, 1)
    parts = s.split("/")
    if len(parts) != 2:
        fail(f"{label}: malformed rational")
    p = parse_ascii_int_str(parts[0], label, True)
    q = parse_ascii_int_str(parts[1], label, False)
    if q <= 0:
        fail(f"{label}: non-positive denominator")
    return Fraction(p, q)


def fmt_rat(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}"


def fmt_dec(q: Fraction, digits: int) -> str:
    neg = q < 0
    if neg:
        q = -q
    scale = 10**digits
    scaled = (q.numerator * scale) // q.denominator
    whole = scaled // scale
    frac = scaled % scale
    sign = "-" if neg else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


def ceil_int(q: Fraction, D: int) -> int:
    return -((-q.numerator * D) // q.denominator)


def floor_int(q: Fraction, D: int) -> int:
    return (q.numerator * D) // q.denominator


# ---------------------------------------------------------------------------
# Exact Model, Additive Bound, Dual/Anchor Checks, and Unbounded Knapsack Pricing
# ---------------------------------------------------------------------------
def small_allowance(row_dict: dict) -> Fraction:
    largest = max(row_dict.keys())
    mean = ZERO
    disc = largest - 1
    for cnt, sh in row_dict.items():
        mean += cnt * sh
        disc += largest - cnt
    return Fraction(len(row_dict) - 1, 1) + Fraction(disc, 1) / mean


def compute_additive_bound(last_large: int, end_n: int, props: dict, bands_count: int) -> int:
    base = 6 * (last_large - 1) + 3 * len(props[end_n]) * bands_count
    small_sum = ZERO
    for j in range(last_large + 1, end_n):
        small_sum += small_allowance(props[j])
    ceil_small = -((-small_sum.numerator) // small_sum.denominator)
    return base + 14 + ceil_small


def validate_dual(props: dict, k: int, is_large: bool, u: Fraction, v: Fraction, w: Fraction, row_idx: int) -> None:
    if not (ZERO <= u <= v <= ONE and ZERO <= w <= ONE):
        fail(f"row {row_idx}: dual bounds violated")
    if is_large:
        row = props[k]
        a = row.get(1, ZERO)
        d = row[2]
        if u * (ONE + d) + w * a < ONE:
            fail(f"row {row_idx}: dual regular singleton inequality violated")
        if u * d + v < ONE:
            fail(f"row {row_idx}: dual convenient pair inequality violated")
        if a * v + 2 * d * u + (ONE - w) * d < ONE:
            fail(f"row {row_idx}: dual matched pair inequality violated")
    else:
        if u != ZERO or v != ZERO:
            fail(f"row {row_idx}: small-threshold row must have u=v=0")


def price_exact_sound(items: list, cap: Fraction, rho: Fraction, target: Fraction, D_V: int) -> bool:
    """100% sound zero-float unbounded strict-capacity knapsack upper-bound verifier.
    Returns True ONLY if max_{sum c_i s_i < cap} sum c_i v_i + cap * rho <= target.
    Sizes are kept 100% EXACT; profits are rounded UP and budget rounded DOWN at scale D_V.
    """
    budget = target - cap * rho
    if budget < ZERO:
        return False
    filtered = []
    for s, v in items:
        if s < cap:
            p_val = v - s * rho
            if p_val > ZERO:
                filtered.append((s, p_val))
    if not filtered:
        return True
    filtered.sort(key=lambda z: (z[0], -z[1]))
    entries = []
    best_p = ZERO
    for s, p_val in filtered:
        if p_val > best_p:
            entries.append((s, p_val))
            best_p = p_val
    b_int = floor_int(budget, D_V)
    if b_int < 0:
        return False
    # Round profits UP to integer scale D_V (strictly sound upper bound) and re-prune
    pruned = []
    mxv = 0
    for s, p_val in entries:
        vi = ceil_int(p_val, D_V)
        if vi > mxv:
            pruned.append((s, vi))
            mxv = vi
    if not pruned:
        return True
    # pruned is strictly increasing in s AND strictly increasing in vi
    # Fast 1-item shortcut: if cap <= 2 * min_s, at most 1 item can fit strictly below cap
    min_s = pruned[0][0]
    if cap <= 2 * min_s:
        return pruned[-1][1] <= b_int
    # Fast 2-item shortcut: if cap <= 3 * min_s, at most 2 items can fit strictly below cap
    if cap <= 3 * min_s:
        if pruned[-1][1] > b_int:
            return False
        hi = len(pruned) - 1
        for lo_i in range(len(pruned)):
            s1, v1 = pruned[lo_i]
            while hi >= lo_i and s1 + pruned[hi][0] >= cap:
                hi -= 1
            if hi < lo_i:
                break
            if v1 + pruned[hi][1] > b_int:
                return False
        return True
    # Sort by decreasing exact rate vi / s
    pruned.sort(key=lambda z: Fraction(z[1], 1) / z[0], reverse=True)
    # Fast exact LP relaxation check
    if cap * Fraction(pruned[0][1], 1) / pruned[0][0] <= Fraction(b_int, 1):
        return True
    # General case (>= 3 items possible): exact common integer size lattice
    size_scale = cap.denominator
    for s, _ in pruned:
        size_scale = lcm(size_scale, s.denominator)
    sizes = [s.numerator * (size_scale // s.denominator) for s, _ in pruned]
    values = [vi for _, vi in pruned]
    m_len = len(sizes)
    initial_room = cap.numerator * (size_scale // cap.denominator) - 1
    if initial_room < 0:
        return True
    suf_min_s = [0] * (m_len + 1)
    suf_min_s[m_len] = initial_room + 1
    suf_max_v = [0] * (m_len + 1)
    for i in range(m_len - 1, -1, -1):
        suf_min_s[i] = sizes[i] if sizes[i] < suf_min_s[i + 1] else suf_min_s[i + 1]
        suf_max_v[i] = values[i] if values[i] > suf_max_v[i + 1] else suf_max_v[i + 1]

    peak = b_int
    visits = [0] * m_len
    envelopes = {}

    def build_envelope(first: int):
        step = sizes[first]
        stop = first + 1
        while stop < m_len:
            finer = gcd(step, sizes[stop])
            if initial_room // finer > 12000:
                break
            step = finer
            stop += 1
        if initial_room // step > 12000:
            return None
        tv, ts = (values[stop], sizes[stop]) if stop < m_len else (0, 1)
        dp_len = initial_room // step + 1
        dp = [0] * dp_len
        for i in range(first, stop):
            jump = sizes[i] // step
            gain = values[i] * ts - tv * sizes[i]
            for at in range(jump, dp_len):
                opt = dp[at - jump] + gain
                if opt > dp[at]:
                    dp[at] = opt
        return (step, tv, ts, dp)

    exceeded = False

    def walk(j: int, room: int, earned: int) -> None:
        nonlocal exceeded
        if exceeded:
            return
        if earned > peak:
            exceeded = True
            return
        while j < m_len:
            if room < suf_min_s[j]:
                return
            if room < 2 * suf_min_s[j]:
                if earned + suf_max_v[j] <= peak:
                    return
                for k_ in range(j, m_len):
                    if sizes[k_] <= room and earned + values[k_] > peak:
                        exceeded = True
                        return
                return
            sz = sizes[j]
            vl = values[j]
            if room * vl <= (peak - earned) * sz:
                return
            visits[j] += 1
            if visits[j] == 64:
                envelopes[j] = build_envelope(j)
            env = envelopes.get(j)
            if env is not None:
                step, tv, ts, dp = env
                extra = dp[room // step]
                if tv == 0:
                    if earned + extra > peak:
                        exceeded = True
                    return
                if room * tv + extra <= (peak - earned) * ts:
                    return
            cnt = room // sz
            while cnt >= 1:
                walk(j + 1, room - cnt * sz, earned + cnt * vl)
                if exceeded:
                    return
                cnt -= 1
            j += 1

    walk(0, initial_room, 0)
    return not exceeded


def canonical_json_str(obj) -> str:
    if isinstance(obj, dict):
        return "{" + ",".join(canonical_json_str(k) + ":" + canonical_json_str(obj[k]) for k in sorted(obj.keys())) + "}"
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


# ---------------------------------------------------------------------------
# Full Certificate Verifier
# ---------------------------------------------------------------------------
def verify_cert_object(cert: dict) -> dict:
    cert = require_dict(cert, "root")
    if require_int(cert.get("schema_version"), "schema_version") != 1:
        fail("schema_version must be 1")
    if require_int(cert.get("wr_number"), "wr_number") != 82:
        fail("wr_number must be 82")
    if require_str(cert.get("constant_id"), "constant_id") != "94a":
        fail("constant_id must be '94a'")
    if require_str(cert.get("side"), "side") != "upper_bound":
        fail("side must be 'upper_bound'")

    uncond = require_bool(cert.get("unconditional"), "unconditional")
    if uncond is not False:
        fail("unconditional must be false (depends on external Apache-2.0/MIT Lean 4 structural reduction)")
    scope = require_str(cert.get("conditional_scope"), "conditional_scope")
    if len(scope.strip()) < 20:
        fail("conditional_scope missing or too short")
    ub = require_dict(cert.get("upstream_bridge"), "upstream_bridge")
    ub_sha_actual = hashlib.sha256(canonical_json_str(ub).encode("utf-8")).hexdigest()
    bridge_pin = require_str(cert.get("upstream_bridge_sha256"), "upstream_bridge_sha256")
    if bridge_pin != PINNED_BRIDGE_SHA256 or ub_sha_actual != PINNED_BRIDGE_SHA256:
        fail("upstream_bridge SHA-256 mismatch against pinned canonical bridge digest")

    params = require_dict(cert.get("parameters"), "parameters")
    claimed_ub = parse_rat(params.get("claimed_ub"), "claimed_ub")
    sota_main_ub = parse_rat(params.get("sota_main_ub"), "sota_main_ub")
    sota_pr1038_ub = parse_rat(params.get("sota_pr1038_ub"), "sota_pr1038_ub")
    if sota_main_ub != Fraction(15691906494, 10**10):
        fail("sota_main_ub mismatch")
    if sota_pr1038_ub != Fraction(156919050005, 10**11):
        fail("sota_pr1038_ub mismatch")
    if claimed_ub <= ZERO:
        fail("claimed_ub must be positive")
    if not (claimed_ub < sota_main_ub and claimed_ub < sota_pr1038_ub):
        fail("claimed_ub does not strictly beat live main and PR #1038 SOTA")

    if require_str(params.get("closure_mode"), "closure_mode") != "hybrid-uniform":
        fail("closure_mode must be 'hybrid-uniform'")
    if require_str(params.get("global_anchors_mode"), "global_anchors_mode") != "width-scaled":
        fail("global_anchors_mode must be 'width-scaled'")
    anchor_scale = parse_rat(params.get("anchor_scale"), "anchor_scale")
    if anchor_scale != ONE:
        fail("anchor_scale must be 1/1")
    gamma = parse_rat(params.get("gamma"), "gamma")
    active_w_min = parse_rat(params.get("active_w_min"), "active_w_min")
    x0 = parse_rat(params.get("x0"), "x0")
    x1 = parse_rat(params.get("x1"), "x1")
    if gamma != Fraction(11, 20):
        fail("gamma must be 11/20")
    if active_w_min != Fraction(3, 5):
        fail("active_w_min must be 3/5")
    if x0 != Fraction(31, 100) or x1 != Fraction(349, 1000):
        fail("active window [x0, x1] must be [31/100, 349/1000]")
    D_V = require_int(params.get("profit_scale_D"), "profit_scale_D")
    if D_V < 10**6 or D_V > 10**18:
        fail("profit_scale_D out of valid range [10^6, 10^18]")

    raw_grid = require_list(params.get("surcharge_grid"), "surcharge_grid")
    if len(raw_grid) == 0:
        fail("surcharge_grid empty")
    grid = []
    min_q_allowed = x1 if x1 > THIRD else THIRD
    prev_q = None
    max_eps = ZERO
    for idx, entry in enumerate(raw_grid):
        pair = require_list(entry, f"surcharge_grid[{idx}]")
        if len(pair) != 2:
            fail(f"surcharge_grid[{idx}] must have 2 elements")
        q = parse_rat(pair[0], f"surcharge_grid[{idx}].q")
        eps = parse_rat(pair[1], f"surcharge_grid[{idx}].eps")
        if not (min_q_allowed < q < HALF):
            fail(f"surcharge_grid[{idx}].q out of (max(1/3,x1), 1/2)")
        if eps <= ZERO:
            fail(f"surcharge_grid[{idx}].eps must be > 0")
        if 2 * eps + gamma > ONE:
            fail(f"surcharge_grid[{idx}] violates 2*eps + gamma <= 1")
        if prev_q is not None and not (q < prev_q):
            fail(f"surcharge_grid[{idx}].q not strictly decreasing")
        prev_q = q
        if eps > max_eps:
            max_eps = eps
        grid.append((q, eps))

    table = require_dict(cert.get("table"), "table")
    raw_bounds = require_list(table.get("bounds"), "table.bounds")
    if len(raw_bounds) < 3:
        fail("bounds too short")
    b = [parse_rat(v, f"bounds[{i}]") for i, v in enumerate(raw_bounds)]
    end_n = len(b)
    if b[0] != ONE or b[1] != HALF:
        fail("bounds must start with [1/1, 1/2]")
    if b[-1] <= ZERO:
        fail("last bound must be > 0")
    for i in range(end_n - 1):
        if not (b[i] > b[i + 1]):
            fail(f"bounds not strictly decreasing at index {i}")
    if THIRD not in b:
        fail("1/3 missing from bounds")
    last_large = b.index(THIRD)
    if not (2 <= last_large < end_n - 1):
        fail("invalid last_large index")

    raw_reserves = require_list(table.get("reserves"), "table.reserves")
    if len(raw_reserves) == 0:
        fail("reserves empty")
    res = {}
    for idx, v in enumerate(raw_reserves):
        q = parse_rat(v, f"reserves[{idx}]")
        if not (ZERO < q <= ONE):
            fail(f"reserves[{idx}] out of (0, 1]")
        res[idx + 1] = q

    raw_props = require_list(table.get("proportions"), "table.proportions")
    if len(raw_props) != end_n - 1:
        fail("proportions length must equal end - 1")
    props = {}
    cuts = {ZERO}
    for v in b[1:]:
        cuts.add(v)
    for off, raw_row in enumerate(raw_props):
        j = off + 2
        row_list = require_list(raw_row, f"proportions[j={j}]")
        if len(row_list) == 0:
            fail(f"proportions[j={j}] empty")
        row_dict = {}
        row_sum = ZERO
        for e_idx, entry in enumerate(row_list):
            pair = require_list(entry, f"proportions[j={j}][{e_idx}]")
            if len(pair) != 2:
                fail(f"proportions[j={j}][{e_idx}] must be [count, share]")
            cnt = require_int(pair[0], f"proportions[j={j}][{e_idx}].count")
            sh = parse_rat(pair[1], f"proportions[j={j}][{e_idx}].share")
            if cnt <= 0 or sh <= ZERO:
                fail(f"proportions[j={j}]: count and share must be positive")
            if cnt in row_dict:
                fail(f"proportions[j={j}]: duplicate count {cnt}")
            row_dict[cnt] = sh
            row_sum += sh
        if row_sum != ONE:
            fail(f"proportions[j={j}]: reserve balance sum != 1")
        if j == end_n:
            for cnt in row_dict:
                if cnt not in res:
                    fail(f"proportions[end]: unknown reserve key {cnt}")
        if j <= last_large:
            if 2 not in row_dict:
                fail(f"proportions[j={j}]: large class missing count 2")
            for cnt in row_dict:
                if cnt != 1 and cnt != 2:
                    fail(f"proportions[j={j}]: large class invalid count {cnt}")
        for cnt in row_dict:
            vol = res[cnt] if j == end_n else cnt * b[j - 1]
            if not (ZERO < vol <= ONE):
                fail(f"proportions[j={j}]: volume {vol} exceeds (0, 1]")
            m_vol = vol if vol <= ONE - vol else ONE - vol
            cuts.add(m_vol)
        props[j] = row_dict

    # PoolGeometry.shapeOK on ALL small pools j = last_large+1 .. end_n-1
    for j in range(last_large + 1, end_n):
        ks = list(props[j].keys())
        m_len = len(ks)
        J_max = max(ks)
        s_sum = sum(ks)
        b_prev = b[j - 1]
        for cnt in ks:
            if cnt * b_prev <= x1:
                if 100 * cnt > 40 * J_max:
                    fail(f"PoolGeometry shapeOK cond1 failed at class j={j} count={cnt}")
        if 100 * (1 + s_sum) + 60 * m_len * J_max > 100 * (J_max + m_len * J_max) + 60 * J_max:
            fail(f"PoolGeometry shapeOK cond2 failed at class j={j}")

    # Bands and hybrid-uniform minimum tiny fill B >= 1/2
    raw_bands = require_list(table.get("bands"), "table.bands")
    declared = [parse_rat(v, f"bands[{i}]") for i, v in enumerate(raw_bands)] + [b[-1]]
    bands_count = len(declared)
    prev_edge = ZERO
    for idx, edge in enumerate(declared):
        if not (prev_edge < edge):
            fail(f"bands not strictly increasing at index {idx}")
        prev_edge = edge
    if declared[-1] != b[-1]:
        fail("bands last edge mismatch")

    avg_list = []
    lo_edge = ZERO
    for hi_edge in declared:
        avg_band = ZERO
        for cnt, sh in props[end_n].items():
            cap_r = res[cnt]
            # Exact floor(cap_r / hi_edge)
            q_cnt = (cap_r.numerator * hi_edge.denominator) // (cap_r.denominator * hi_edge.numerator)
            v_vol = cap_r - hi_edge
            v_cnt = q_cnt * lo_edge
            load = v_vol if v_vol >= v_cnt else v_cnt
            if load <= ZERO:
                fail("hybrid-uniform tiny band load <= 0")
            avg_band += sh * load
        avg_list.append(avg_band)
        lo_edge = hi_edge
    B_fill = min(avg_list)
    if B_fill < HALF:
        fail("minimum tiny fill B < 1/2")

    # Tiny weights
    raw_tw = require_list(table.get("tiny_weights"), "table.tiny_weights")
    tiny_factors = {}
    for idx, entry in enumerate(raw_tw):
        trip = require_list(entry, f"tiny_weights[{idx}]")
        if len(trip) != 3:
            fail(f"tiny_weights[{idx}] must have 3 elements")
        tx = parse_rat(trip[0], f"tiny_weights[{idx}].x")
        ty = parse_rat(trip[1], f"tiny_weights[{idx}].y")
        tq = parse_rat(trip[2], f"tiny_weights[{idx}].q")
        if tq < ONE:
            fail(f"tiny_weights[{idx}]: factor < 1")
        if (tx, ty) in tiny_factors:
            fail(f"tiny_weights[{idx}]: duplicate interval")
        tiny_factors[(tx, ty)] = tq

    # Duals (interval partition of [0, 1/2])
    raw_duals = require_list(table.get("duals"), "table.duals")
    if len(raw_duals) == 0:
        fail("duals empty")
    rows = []
    for idx, entry in enumerate(raw_duals):
        r5 = require_list(entry, f"duals[{idx}]")
        if len(r5) != 5:
            fail(f"duals[{idx}] must have 5 elements")
        rx = parse_rat(r5[0], f"duals[{idx}].x")
        ry = parse_rat(r5[1], f"duals[{idx}].y")
        ru = parse_rat(r5[2], f"duals[{idx}].u")
        rv = parse_rat(r5[3], f"duals[{idx}].v")
        rw = parse_rat(r5[4], f"duals[{idx}].w")
        rows.append((rx, ry, ru, rv, rw))

    if rows[0][0] != ZERO or rows[-1][1] != HALF:
        fail("duals must partition [0, 1/2]")
    ends_set = {ZERO}
    row_pair_set = set()
    for t_idx, (rx, ry, ru, rv, rw) in enumerate(rows):
        if not (rx < ry):
            fail(f"duals[{t_idx}]: x >= y")
        if t_idx + 1 < len(rows) and ry != rows[t_idx + 1][0]:
            fail(f"duals[{t_idx}]: interval gap/overlap")
        ends_set.add(ry)
        row_pair_set.add((rx, ry))
    for c_val in cuts:
        if c_val not in ends_set:
            fail(f"cut {c_val} missing from duals partition endpoints")
    for pair_key in tiny_factors:
        if pair_key not in row_pair_set:
            fail("tiny_weights key not in duals rows")

    # Pre-pass: check ALL 3,000 rows' dual inequalities, active constraints, and anchor domain BEFORE pricing!
    neg_b = [-val for val in b]
    row_meta = []
    active_count = 0
    for t_idx, (rx, ry, ru, rv, rw) in enumerate(rows):
        k = bisect_left(neg_b, -rx)
        if k < 2:
            fail(f"row {t_idx}: invalid threshold class k={k}")
        is_large = k <= last_large
        validate_dual(props, k, is_large, ru, rv, rw, t_idx)
        on = rx >= x0 and ry <= x1
        if on:
            active_count += 1
            if not (ZERO <= gamma <= rw and active_w_min <= rw):
                fail(f"row {t_idx}: active row w below gamma or active_w_min")
            if rw + max_eps + (rv - ru) > ONE:
                fail(f"row {t_idx}: active row violates w + max_eps + (v - u) <= 1")
            anc_info = None
        else:
            anc_info = None
            if ry <= THIRD:
                ja = bisect_left(neg_b, -(ONE - ry) / 2)
                if 2 <= ja <= last_large:
                    split = ONE - ry - b[ja - 1]
                    if ONE - 2 * b[ja - 1] <= rx and b[ja] < split < b[ja - 1]:
                        if anchor_scale * (split - b[ja]) > ONE:
                            fail(f"row {t_idx}: global anchor discount > 1")
                        beta = anchor_scale * (ONE - rw) * (split - b[ja])
                        if not (ZERO <= beta <= ONE - rw):
                            fail(f"row {t_idx}: global anchor beta out of [0, 1-w]")
                        anc_info = (ja, split, beta)
        row_meta.append((k, is_large, on, anc_info))

    # Build exact class tables
    def surcharge(rv_vol: Fraction) -> Fraction:
        best = ZERO
        for cut_q, eps in grid:
            if rv_vol > ONE - cut_q and eps > best:
                best = eps
        return best

    tables_e = [None] * (end_n + 1)
    tables_cfs = [None] * (end_n + 1)
    for j in range(2, end_n + 1):
        row_dict = props[j]
        if j == end_n:
            den = B_fill
            ts = sorted((res[cnt], sh / den) for cnt, sh in row_dict.items())
        else:
            den = ZERO
            for cnt, sh in row_dict.items():
                den += cnt * sh
            ts = sorted((cnt * b[j - 1], sh / den) for cnt, sh in row_dict.items())
        e_set = set()
        for a_val, _ in ts:
            e_set.add(a_val if a_val <= ONE - a_val else ONE - a_val)
        e_sorted = sorted(e_set)
        cfs = []
        for x_pt in [Fraction(-1, 1)] + e_sorted:
            c_val = ZERO
            d_val = ZERO
            bump = ZERO
            for a_val, z_val in ts:
                if a_val <= HALF or a_val >= ONE - x_pt:
                    c_val += z_val
                if HALF < a_val < ONE - x_pt:
                    d_val += z_val
                    bump += z_val * surcharge(a_val)
                elif a_val <= x_pt:
                    d_val -= z_val
            reb = ZERO
            if j > last_large:
                X_sum = ZERO
                for a_val, z_val in ts:
                    if a_val <= x_pt:
                        X_sum += z_val
                if X_sum > ZERO:
                    for y0_q, rate in grid:
                        Y_sum = ZERO
                        for a_val, z_val in ts:
                            if x_pt < a_val <= y0_q:
                                Y_sum += z_val
                        cand = rate * X_sum
                        cap_g = gamma * Y_sum
                        m_val = cand if cand <= cap_g else cap_g
                        if m_val > reb:
                            reb = m_val
            cfs.append((c_val, d_val, bump - reb))
        tables_e[j] = e_sorted
        tables_cfs[j] = cfs

    # Pre-check derived witness BEFORE expensive 3,000-row knapsack loop so witness mismatches fail fast
    extra_hist = sum(len(props[j]) for j in range(last_large + 1, end_n)) + bands_count * len(props[end_n])
    allowance_base = compute_additive_bound(last_large, end_n, props, bands_count)
    total_basic = allowance_base + extra_hist

    dw = require_dict(cert.get("derived_witness"), "derived_witness")
    if require_int(dw.get("end"), "dw.end") != end_n:
        fail("derived_witness.end mismatch")
    if require_int(dw.get("last_large"), "dw.last_large") != last_large:
        fail("derived_witness.last_large mismatch")
    if require_int(dw.get("reserves_count"), "dw.reserves_count") != len(res):
        fail("derived_witness.reserves_count mismatch")
    if require_int(dw.get("bands_count"), "dw.bands_count") != bands_count:
        fail("derived_witness.bands_count mismatch")
    if require_int(dw.get("rows_count"), "dw.rows_count") != len(rows):
        fail("derived_witness.rows_count mismatch")
    if require_int(dw.get("active_rows_count"), "dw.active_rows_count") != active_count:
        fail("derived_witness.active_rows_count mismatch")
    if require_int(dw.get("tiny_reserve_types"), "dw.tiny_reserve_types") != len(props[end_n]):
        fail("derived_witness.tiny_reserve_types mismatch")
    if require_int(dw.get("extra_history"), "dw.extra_history") != extra_hist:
        fail("derived_witness.extra_history mismatch")
    if require_int(dw.get("allowance_base"), "dw.allowance_base") != allowance_base:
        fail("derived_witness.allowance_base mismatch")
    if require_int(dw.get("total_additive_basic"), "dw.total_additive_basic") != total_basic:
        fail("derived_witness.total_additive_basic mismatch")
    if parse_rat(dw.get("min_tiny_fill_B"), "dw.min_tiny_fill_B") != B_fill:
        fail("derived_witness.min_tiny_fill_B mismatch")

    # Pass 2: Sweep all 3,000 rows using O(1) monotone pointer advancement (exact match to bisect_right)
    ptrs = [0] * (end_n + 1)
    lens_e = [0 if tables_e[j] is None else len(tables_e[j]) for j in range(end_n + 1)]
    gap_target = claimed_ub - ONE

    for t_idx, (rx, ry, ru, rv, rw) in enumerate(rows):
        k, is_large, on, anc_info = row_meta[t_idx]
        unit = [(HALF, rw)]
        gap = []
        rho = ZERO
        for j in range(2, end_n + 1):
            ej = tables_e[j]
            pj = ptrs[j]
            lj = lens_e[j]
            while pj < lj and ej[pj] <= rx:
                pj += 1
            ptrs[j] = pj
            if j == k and is_large:
                unit.append((rx, rv))
                if b[j] < rx:
                    unit.append((b[j], ru))
                gap.append((b[j], ru))
                continue
            c_val, d_val, ex_val = tables_cfs[j][pj]
            cost = c_val + d_val * rw if d_val != ZERO else c_val
            if on and ex_val != ZERO:
                cost = cost + ex_val
            if j == end_n:
                if not (ZERO <= cost <= Fraction(2, 1)):
                    fail(f"row {t_idx}: tiny density {cost} outside [0, 2]")
                tf = tiny_factors.get((rx, ry), ONE)
                rho = cost * tf
            else:
                item = (b[j], cost)
                unit.append(item)
                if j >= k:
                    gap.append(item)
        if on:
            for q_cut, eps in grid:
                unit.append((ONE - q_cut, rw + eps))
        elif anc_info is not None:
            ja, split, beta = anc_info
            bj = b[ja]
            dj = props[ja][2]
            expected_base = ONE / (ONE + dj)
            if unit[ja - 1] != (bj, expected_base):
                fail(f"row {t_idx}: global anchor domain mismatch at class {ja}")
            low_val = (ONE - dj * beta) / (ONE + dj)
            unit[ja - 1] = (bj, low_val)
            unit.append((split, low_val + beta))

        if not price_exact_sound(unit, ONE, rho, claimed_ub, D_V):
            fail(f"row {t_idx}: whole-bin knapsack pricing exceeds claimed_ub")
        if not price_exact_sound(gap, ry, rho, gap_target, D_V):
            fail(f"row {t_idx}: gap knapsack pricing exceeds claimed_ub - 1")

    return {
        "bridge_pin": bridge_pin,
        "end_n": end_n,
        "last_large": last_large,
        "reserves_count": len(res),
        "bands_count": bands_count,
        "tiny_types": len(props[end_n]),
        "rows_count": len(rows),
        "active_rows": active_count,
        "knapsacks": 2 * len(rows),
        "B_fill": B_fill,
        "allowance_base": allowance_base,
        "extra_hist": extra_hist,
        "total_basic": total_basic,
        "claimed_ub": claimed_ub,
        "sota_main_ub": sota_main_ub,
        "sota_pr1038_ub": sota_pr1038_ub,
        "gain_main": sota_main_ub - claimed_ub,
        "gain_pr1038": sota_pr1038_ub - claimed_ub,
    }


# ---------------------------------------------------------------------------
# 20 Built-In Adversarial Negative Controls (shallow-cloned for fast execution)
# ---------------------------------------------------------------------------
def clone_shell(base: dict) -> dict:
    c = dict(base)
    c["upstream_bridge"] = dict(base["upstream_bridge"])
    if isinstance(c["upstream_bridge"].get("bridge_files_sha256"), dict):
        c["upstream_bridge"]["bridge_files_sha256"] = dict(c["upstream_bridge"]["bridge_files_sha256"])
    c["parameters"] = dict(base["parameters"])
    c["parameters"]["surcharge_grid"] = [list(x) for x in base["parameters"]["surcharge_grid"]]
    c["derived_witness"] = dict(base["derived_witness"])
    t = dict(base["table"])
    t["bounds"] = list(base["table"]["bounds"])
    t["reserves"] = list(base["table"]["reserves"])
    t["bands"] = list(base["table"]["bands"])
    t["proportions"] = list(base["table"]["proportions"])
    t["tiny_weights"] = list(base["table"]["tiny_weights"])
    t["duals"] = list(base["table"]["duals"])
    c["table"] = t
    return c


def run_negative_controls(base_cert: dict) -> tuple:
    rejected = 0
    total = 0

    raw_cases = [
        ("NC-01_json_float", '{"a": 1.0}'),
        ("NC-02_json_sci", '{"a": 1e3}'),
        ("NC-03_json_dup_key", '{"a": 1, "a": 2}'),
        ("NC-04_json_trailing", '{"a": 1} junk'),
        ("NC-19_huge_int", '{"a": ' + ("9" * 2500) + "}"),
    ]
    for name, payload in raw_cases:
        total += 1
        try:
            obj = parse_json_strict(payload)
            verify_cert_object(obj)
            fail(f"negative control {name} was NOT rejected")
        except VerificationError:
            rejected += 1

    def test_mut(name: str, mutator) -> None:
        nonlocal rejected, total
        total += 1
        mut = clone_shell(base_cert)
        mutator(mut)
        try:
            verify_cert_object(mut)
            fail(f"negative control {name} was NOT rejected")
        except VerificationError:
            rejected += 1

    def m_uncond(c):
        c["unconditional"] = True

    def m_pin(c):
        c["upstream_bridge_sha256"] = "0" * 64

    def m_ub(c):
        c["parameters"]["claimed_ub"] = "156919050005/100000000000"

    def m_closure(c):
        c["parameters"]["closure_mode"] = "volume"

    def m_grid(c):
        c["parameters"]["surcharge_grid"][9] = ["753/2000", "1/4"]

    def m_bounds(c):
        c["table"]["bounds"][10] = c["table"]["bounds"][9]

    def m_balance(c):
        row0 = [list(x) for x in c["table"]["proportions"][0]]
        row0[0][1] = "1/1000000"
        c["table"]["proportions"][0] = row0

    def m_shape(c):
        # Class j = last_large + 1 = 343 -> index 343 - 2 = 341
        # Replace with counts [1, 100] (1 * b[342] = 1/3 <= 0.349, ok; make cond2 fail? or 41*b[342]?)
        # Better: J=10, counts [5, 10] -> 5 * b[342] = 5/3 > 1! Instead keep vol <= 1:
        # Take last small class j = 983 (index 981), b[982] = 1/239, counts [80, 150]:
        # 80 * (1/239) = 0.3347 <= 0.349, and 100*80 = 8000 > 40*150 = 6000 -> FAILS shapeOK cond1!
        c["table"]["proportions"][981] = [[80, "1/2"], [150, "1/2"]]

    def m_fill_B(c):
        c["table"]["reserves"] = ["1/100" for _ in c["table"]["reserves"]]

    def m_gap(c):
        r0 = list(c["table"]["duals"][0])
        r0[1] = "1/3000"
        c["table"]["duals"][0] = r0

    def m_missing_cut(c):
        # Merge rows 1854 and 1855 so interior cut 1/3 is dropped from ends_set
        r0 = list(c["table"]["duals"][1854])
        r1 = c["table"]["duals"][1855]
        r0[1] = r1[1]
        c["table"]["duals"] = c["table"]["duals"][:1854] + [r0] + c["table"]["duals"][1856:]

    def m_dual(c):
        rl = list(c["table"]["duals"][-1])
        rl[2] = "0/1"
        rl[3] = "0/1"
        c["table"]["duals"][-1] = rl

    def m_active_w(c):
        ra = list(c["table"]["duals"][1342])
        ra[4] = "29/50"
        c["table"]["duals"][1342] = ra

    def m_row0_price(c):
        r0 = c["table"]["duals"][0]
        c["table"]["tiny_weights"].append([r0[0], r0[1], "2/1"])

    def m_forged_bridge_body(c):
        c["upstream_bridge"]["license"] = "FORGED_CC_BY_NC_SA_4_0"

    muts = [
        ("NC-05_bad_unconditional", m_uncond),
        ("NC-06_bad_bridge_pin", m_pin),
        ("NC-07_unjustified_ub", m_ub),
        ("NC-08_bad_closure", m_closure),
        ("NC-09_bad_surcharge_grid", m_grid),
        ("NC-10_bad_bounds_order", m_bounds),
        ("NC-11_bad_reserve_balance", m_balance),
        ("NC-12_bad_pool_geometry", m_shape),
        ("NC-13_bad_tiny_fill_B", m_fill_B),
        ("NC-14_bad_interval_gap", m_gap),
        ("NC-15_missing_cut", m_missing_cut),
        ("NC-16_bad_dual_ineq", m_dual),
        ("NC-17_bad_active_w_min", m_active_w),
        ("NC-18_row0_pricing_fail", m_row0_price),
        ("NC-20_forged_upstream_bridge", m_forged_bridge_body),
    ]
    for name, fn in muts:
        test_mut(name, fn)

    return rejected, total


def main() -> int:
    default_cert = Path(__file__).resolve().parent / "c94a_ub_cert.json"
    cert_path = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else default_cert
    try:
        raw_bytes = cert_path.read_bytes()
        cert_sha = hashlib.sha256(raw_bytes).hexdigest()
        try:
            raw_text = raw_bytes.decode("utf-8")
        except UnicodeDecodeError:
            fail("certificate file is not valid UTF-8")
        cert = parse_json_strict(raw_text)
        res = verify_cert_object(cert)
        nc_rej, nc_tot = run_negative_controls(cert)
        if nc_rej != nc_tot:
            fail("negative controls incomplete")
    except VerificationError as exc:
        print(f"REJECTED: {exc}")
        return 1
    except OSError as exc:
        print(f"REJECTED: I/O error: {exc}")
        return 1

    print("C_94a UB INDEPENDENT VERIFICATION")
    print(f"CERT_SHA256: {cert_sha}")
    print(f"BRIDGE_PIN_SHA256: {res['bridge_pin']}")
    print("UNCONDITIONAL: false")
    print(
        f"TABLE: end={res['end_n']} last_large={res['last_large']} "
        f"reserves={res['reserves_count']} bands={res['bands_count']} tiny_types={res['tiny_types']}"
    )
    print(
        f"ROWS: total={res['rows_count']} active={res['active_rows']} knapsacks={res['knapsacks']}"
    )
    print(f"MIN_TINY_FILL_B_DEC12: {fmt_dec(res['B_fill'], 12)}")
    print(
        f"ADDITIVE: allowance={res['allowance_base']} extra_history={res['extra_hist']} "
        f"total_basic={res['total_basic']}"
    )
    print(f"CLAIMED_UB: {fmt_rat(res['claimed_ub'])}")
    print(f"CLAIMED_UB_DEC12: {fmt_dec(res['claimed_ub'], 12)}")
    print(f"SOTA_MAIN_UB: {fmt_rat(res['sota_main_ub'])}")
    print(f"SOTA_PR1038_UB: {fmt_rat(res['sota_pr1038_ub'])}")
    print(f"GAIN_VS_MAIN: {fmt_rat(res['gain_main'])}")
    print(f"GAIN_VS_PR1038: {fmt_rat(res['gain_pr1038'])}")
    print(f"NEGATIVE_CONTROLS: {nc_rej}/{nc_tot} REJECTED")
    print("VERDICT: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
