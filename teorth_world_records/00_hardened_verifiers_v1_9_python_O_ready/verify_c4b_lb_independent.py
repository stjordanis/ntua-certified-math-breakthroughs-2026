#!/usr/bin/env python3
"""
Engine 1 Independent Zero-Float Pure-Stdlib Verifier for C_4b Lower Bound
(Furstenberg-Sarkozy Square-Difference Constant).

Verifies C_4b >= 7580764655429/10000000000000 = 0.7580764655429 strictly beating
live teorth/optimizationproblems SOTA [Tir2026-4b] 303230586217/400000000000
= 0.7580764655425 by +4.0e-13, using an original depth-32 binary first-return
dictionary (452 leaves, 66,435 directed 2-adic precedence edges; extending
[Chen2026]'s depth-23 / 317-leaf schedule by 9 full levels) and re-optimized
exact rational budgets on the Apache-2.0 [Chen2026] / public-domain [Nas2026b]
basis.

Engineering guarantees:
  - Pure Python stdlib ONLY (0 third-party imports, 0 math import).
  - ZERO floats, ZERO float literals, ZERO ast.Assert, ZERO eval/exec.
  - Strict JSON loader rejecting floats, duplicate keys, non-finite constants,
    and invalid unicode escapes.
  - Exact 2^160 outward-rounded pure-integer log/power inequalities.
  - 14 built-in adversarial negative controls.
"""

import copy
import hashlib
import json
import sys
import time
from bisect import insort
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

SCALE_BITS = 160
SCALE = 1 << SCALE_BITS
LIVE_SOTA_NUM = 303230586217
LIVE_SOTA_DEN = 400000000000
LIVE_SOTA = Fraction(LIVE_SOTA_NUM, LIVE_SOTA_DEN)
MAX_INT_BITS = 512
ALLOWED_PALEY_PRIMES = {3, 7, 11, 31, 59, 103}
# Hardcoded canonical SHA-256 pin for [Chen2026] (19, 23) chords_437 table (DEF-THETA-C4B-01)
PIN_CHORDS_437_SHA256 = "3ae319e8c1ca249769bc09e5938085fa2de5ba192b1102f1e8bcda57b7871849"


class CertRejectError(Exception):
    pass


def req(cond, msg):
    if not cond:
        raise CertRejectError(msg)


# ---------------------------------------------------------------------------
# Strict Zero-Float, Zero-Duplicate-Key JSON Loader
# ---------------------------------------------------------------------------
def _reject_float(s):
    raise CertRejectError(f"JSON float literal forbidden: {s}")


def _reject_const(s):
    raise CertRejectError(f"JSON non-finite constant forbidden: {s}")


def _no_dup_pairs(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise CertRejectError(f"Duplicate JSON key forbidden: {k}")
        out[k] = v
    return out


def _reject_surrogates(root):
    stack = [root]
    while stack:
        cur = stack.pop()
        if isinstance(cur, str):
            try:
                cur.encode("utf-8")
            except UnicodeEncodeError:
                raise CertRejectError("Lone UTF-16 surrogate forbidden in JSON string")
        elif isinstance(cur, dict):
            for k, v in cur.items():
                stack.append(k)
                stack.append(v)
        elif isinstance(cur, list):
            stack.extend(cur)


def parse_strict_json(raw_text):
    req(isinstance(raw_text, str), "JSON input must be text")
    try:
        obj = json.loads(
            raw_text,
            parse_float=_reject_float,
            parse_constant=_reject_const,
            object_pairs_hook=_no_dup_pairs,
        )
    except CertRejectError:
        raise
    except Exception as exc:
        raise CertRejectError(f"Malformed JSON: {exc}")
    req(isinstance(obj, dict), "Top-level JSON must be an object")
    _reject_surrogates(obj)
    return obj


def parse_int_str(val, label):
    req(isinstance(val, str), f"{label}: must be integer string")
    s = val.strip()
    req(len(s) > 0, f"{label}: empty integer string")
    req(s.isascii() and (s.isdigit() or (s[0] == "-" and len(s) > 1 and s[1:].isdigit())), f"{label}: invalid integer '{s}'")
    v = int(s)
    req(v.bit_length() <= MAX_INT_BITS, f"{label}: bit length exceeded")
    return v


def parse_exact_int(val, label):
    req(isinstance(val, int) and not isinstance(val, bool), f"{label}: must be JSON integer")
    req(val.bit_length() <= MAX_INT_BITS, f"{label}: bit length exceeded")
    return val


def parse_exact_rat(val, label):
    req(isinstance(val, str), f"{label}: must be rational string")
    s = val.strip()
    req(len(s) > 0, f"{label}: empty string")
    for bad in (".", "e", "E", " ", "\t", "\n", "\r", "+"):
        req(bad not in s, f"{label}: forbidden char in '{s}'")
    if "/" in s:
        parts = s.split("/")
        req(len(parts) == 2, f"{label}: malformed fraction")
        num = parse_int_str(parts[0], label + ".num")
        den = parse_int_str(parts[1], label + ".den")
        req(den > 0, f"{label}: denominator <= 0")
        return Fraction(num, den)
    return Fraction(parse_int_str(s, label), 1)


# ---------------------------------------------------------------------------
# Pure-Integer Exact 2^160 Outward-Rounded Log and Power Bounds
# ---------------------------------------------------------------------------
def int_gcd(a, b):
    a = abs(a)
    b = abs(b)
    while b:
        a, b = b, a % b
    return a


def int_lcm_list(vals):
    res = 1
    for v in vals:
        g = int_gcd(res, v)
        res = (res // g) * v
    return res


def ceil_div(a, b):
    req(b > 0, "ceil_div: nonpositive denominator")
    return -((-a) // b)


def unit_log(a, b):
    """Outward integer bounds for SCALE * log(a / b), 1 <= a/b <= 2."""
    req(b > 0 and b <= a <= 2 * b, "unit_log: argument out of [1, 2]")
    if a == b:
        return (0, 0)
    lo = (a - b) * SCALE // (a + b)
    hi = ceil_div((a - b) * SCALE, a + b)
    step_lo = lo * lo // SCALE
    step_hi = ceil_div(hi * hi, SCALE)
    acc_lo = 0
    acc_hi = 0
    for j in range(40):
        acc_lo += lo // (2 * j + 1)
        acc_hi += ceil_div(hi, 2 * j + 1)
        lo = lo * step_lo // SCALE
        hi = ceil_div(hi * step_hi, SCALE)
    tail = ceil_div(2 * hi * SCALE, 81 * (SCALE - step_hi))
    return (2 * acc_lo, 2 * acc_hi + tail)


LOG2 = unit_log(2, 1)


def make_log_power_cache():
    log_cache = {}
    pow_cache = {}

    def log_bounds(x):
        if x in log_cache:
            return log_cache[x]
        req(x > 0, "log_bounds: nonpositive argument")
        a, b = x.numerator, x.denominator
        k = a.bit_length() - b.bit_length()
        if k < 0:
            a <<= -k
        else:
            b <<= k
        if a < b:
            a <<= 1
            k -= 1
        lo, hi = unit_log(a, b)
        if k >= 0:
            res = (lo + k * LOG2[0], hi + k * LOG2[1])
        else:
            res = (lo + k * LOG2[1], hi + k * LOG2[0])
        log_cache[x] = res
        return res

    def power_lower(x, f):
        key = (x, f)
        if key in pow_cache:
            return pow_cache[key]
        req(Fraction(0) < x <= Fraction(1) and f >= Fraction(0), "power_lower: domain error")
        if x == Fraction(1) or f == Fraction(0):
            pow_cache[key] = SCALE
            return SCALE
        z = ceil_div(-log_bounds(x)[0] * f.numerator, f.denominator)
        req(0 <= z <= 2 * SCALE, "power_lower: exponent z out of [0, 2]")
        lo = SCALE
        hi = SCALE
        for k in range(45, 0, -1):
            lo, hi = SCALE - ceil_div(z * hi, SCALE * k), SCALE - (z * lo) // (SCALE * k)
        req(lo >= 0, "power_lower: negative lower bound")
        pow_cache[key] = lo
        return lo

    return log_bounds, power_lower


# ---------------------------------------------------------------------------
# Module Verification Subroutines
# ---------------------------------------------------------------------------
def is_prime_int(n):
    if n < 2:
        return False
    d = 2
    while d <= n // d:
        if n % d == 0:
            return False
        d += 1
    return True


def verify_paley_chains(raw_chains):
    req(isinstance(raw_chains, list) and len(raw_chains) == 6, "Expected 6 Paley prime chains")
    seen_p = set()
    out = []
    for entry in raw_chains:
        req(isinstance(entry, list) and len(entry) == 2, "Malformed Paley chain entry")
        p = parse_exact_int(entry[0], "paley.p")
        # Enforce Paley prime whitelist BEFORE primality test or residue loops (DEF-THETA-C4B-03 / P24b)
        req(p in ALLOWED_PALEY_PRIMES, f"Paley p={p} not in allowed prime set {sorted(ALLOWED_PALEY_PRIMES)}")
        chain_raw = entry[1]
        req(isinstance(chain_raw, list) and len(chain_raw) >= 2, "Paley chain too short")
        req(is_prime_int(p) and p % 4 == 3, f"Paley p={p} is not a prime congruent to 3 mod 4")
        req(p not in seen_p, f"Duplicate Paley prime {p}")
        seen_p.add(p)
        chain = [parse_exact_int(x, f"paley[{p}]") for x in chain_raw]
        req(len(set(chain)) == len(chain), f"Paley chain {p} has duplicate residues")
        for x in chain:
            req(0 <= x < p, f"Paley chain {p} residue out of range")
        residues = {(x * x) % p for x in range(1, p)}
        for idx, x in enumerate(chain):
            for y in chain[idx + 1:]:
                req((y - x) % p in residues, f"Paley chain {p} invalid forward difference ({x}->{y})")
        out.append((p, chain))
    req(seen_p == ALLOWED_PALEY_PRIMES, "Unexpected Paley prime set")
    return out


def incoming_dag(points, primes, sign):
    size = len(points)
    masks = [(1 << size) - 1] * size
    for axis, p in enumerate(primes):
        words = [tuple(pt[axis]) for pt in points]
        prefixes = defaultdict(int)
        for i, word in enumerate(words):
            for j in range(1, len(word) + 1):
                prefixes[word[:j]] |= 1 << i
        residues = {(sign * t * t) % p for t in range(1, p)}
        grouped = {}
        for word in set(words):
            mask = prefixes[word]
            for j, digit in enumerate(word):
                for r in residues:
                    mask |= prefixes.get(word[:j] + ((digit - r) % p,), 0)
            grouped[word] = mask
        for i, word in enumerate(words):
            masks[i] &= grouped[word]
    for i in range(size):
        masks[i] ^= 1 << i
        req((masks[i] >> i) == 0, f"(5,43) topological order violation at node {i}")
    return masks


def earliest_starts(masks, widths):
    ends = []
    starts = []
    for i, (mask, w) in enumerate(zip(masks, widths)):
        start = 0
        for v, bit in reversed(ends):
            if mask & bit:
                start = v
                break
        starts.append(start)
        insort(ends, (start + w, 1 << i))
    return starts


def verify_215_module(q215_obj):
    req(isinstance(q215_obj, dict), "q215 must be object")
    for k in ("primes", "points", "width_numerators", "retimed_grid"):
        req(k in q215_obj, f"q215 missing '{k}'")
    primes_raw = q215_obj["primes"]
    req(isinstance(primes_raw, list) and len(primes_raw) == 2, "q215.primes must have len 2")
    primes = [parse_exact_int(x, "q215.primes") for x in primes_raw]
    req(primes == [5, 43], "q215.primes must be [5, 43]")

    pts_raw = q215_obj["points"]
    req(isinstance(pts_raw, list) and len(pts_raw) == 4913, "q215.points must have 4913 nodes")
    pts = []
    seen_words = set()
    for i, pt in enumerate(pts_raw):
        req(isinstance(pt, list) and len(pt) == 2, f"q215.points[{i}] malformed")
        req(isinstance(pt[0], list) and isinstance(pt[1], list), f"q215.points[{i}] words must be lists")
        w0 = [parse_exact_int(d, "pt0") for d in pt[0]]
        w1 = [parse_exact_int(d, "pt1") for d in pt[1]]
        # Strictly enforce 3-digit base-5 and base-43 words matching 215^3 modulus + pairwise distinctness (DEF-THETA-C4B-02)
        req(len(w0) == 3 and len(w1) == 3, f"q215.points[{i}] word length must be (3, 3) for modulus 215^3")
        for d in w0:
            req(0 <= d < 5, "q215 digit out of [0, 4]")
        for d in w1:
            req(0 <= d < 43, "q215 digit out of [0, 42]")
        wkey = (tuple(w0), tuple(w1))
        req(wkey not in seen_words, f"q215.points[{i}] duplicate word pair under modulus 215^3")
        seen_words.add(wkey)
        pts.append([w0, w1])

    wn_raw = q215_obj["width_numerators"]
    req(isinstance(wn_raw, list) and len(wn_raw) == len(pts), "q215.width_numerators bad len")
    widths = [parse_int_str(x, "q215.width") for x in wn_raw]
    for w in widths:
        req(w > 0, "q215 nonpositive initial width")

    inc = incoming_dag(pts, primes, 1)
    rev = incoming_dag(pts[::-1], primes, -1)
    edge_total = sum(x.bit_count() for x in inc)
    req(edge_total == 6031254, f"Unexpected (5,43) edge count: {edge_total}")

    for step in range(4):
        left = earliest_starts(inc, widths)
        right = earliest_starts(rev, widths[::-1])[::-1]
        length = max(l + w for l, w in zip(left, widths))
        if step == 0:
            req(length == 99999974386028, f"Unexpected initial (5,43) length: {length}")
        starts = [(l + length - r - w) // 2 for l, r, w in zip(left, right, widths)]
        ends = [length] * len(pts)
        pending = (1 << len(pts)) - 1
        for j in sorted(range(len(pts)), key=starts.__getitem__):
            preds = inc[j] & pending
            pending ^= preds
            while preds:
                bit = preds & -preds
                ends[bit.bit_length() - 1] = starts[j]
                preds ^= bit
        new_w = [e - s for e, s in zip(ends, starts)]
        for u_w, v_w in zip(widths, new_w):
            req(v_w >= u_w > 0, "(5,43) repack monotonicity failed")
        widths = new_w

    base_w = [Fraction(w, length) for w in widths]
    span = int_lcm_list([w.denominator for w in base_w])
    i_widths = [int(w * span) for w in base_w]
    i_starts = earliest_starts(inc, i_widths)
    i_ends = [s + w for s, w in zip(i_starts, i_widths)]
    req(max(i_ends) <= span, "(5,43) actual span > input span")
    edges = sorted(set([0] + i_starts + i_ends))
    index = {e: idx for idx, e in enumerate(edges)}
    left_idx = [index[x] for x in i_starts]
    right_idx = [index[x] for x in i_ends]

    grid_raw = q215_obj["retimed_grid"]
    req(isinstance(grid_raw, list) and len(grid_raw) == len(edges), "Invalid (5,43) retiming grid length")
    igrid = [parse_int_str(x, "q215.retimed_grid") for x in grid_raw]
    precision = igrid[-1]
    req(len(igrid) == 4858 and igrid[0] == 0 and precision == 10 ** 16, "Invalid (5,43) retiming grid endpoints")
    for idx in range(len(igrid) - 1):
        req(igrid[idx] <= igrid[idx + 1], f"Non-monotone (5,43) retiming grid at {idx}")

    new_starts = [igrid[i] for i in left_idx]
    new_ends = [igrid[i] for i in right_idx]
    result = [y - x for x, y in zip(new_starts, new_ends)]
    for rw in result:
        req(rw > 0, "Nonpositive retimed (5,43) width")

    # Exhaustive verification of ALL 6,031,254 directed precedence edges under retimed intervals
    unfinished = (1 << len(inc)) - 1
    order = sorted(range(len(inc)), key=new_ends.__getitem__)
    cursor = 0
    for j in sorted(range(len(inc)), key=new_starts.__getitem__):
        while cursor < len(order) and new_ends[order[cursor]] <= new_starts[j]:
            unfinished ^= 1 << order[cursor]
            cursor += 1
        req((inc[j] & unfinished) == 0, f"(5,43) precedence edge violated at node {j}")

    return [Fraction(w, precision) for w in result]


def verify_chords_437_module(chords_obj):
    req(isinstance(chords_obj, dict), "chords_437 must be object")
    for k in ("span", "expected_total_count", "rows"):
        req(k in chords_obj, f"chords_437 missing '{k}'")
    span = parse_int_str(chords_obj["span"], "chords_437.span")
    req(span > 0, "chords_437.span <= 0")
    exp_cnt = parse_int_str(chords_obj["expected_total_count"], "chords_437.expected_total_count")
    req(exp_cnt == 3645 * 3645, "chords_437.expected_total_count != 3645^2")
    raw_rows = chords_obj["rows"]
    req(isinstance(raw_rows, list) and len(raw_rows) >= 1, "chords_437.rows empty")

    weights = {}
    total_count = 0
    h_chords = hashlib.sha256()
    h_chords.update(f"C4B_CHORDS437_V1\nspan={span}\ncnt={exp_cnt}\n".encode("ascii"))
    for idx, row in enumerate(raw_rows):
        req(isinstance(row, list) and len(row) == 4, f"chords_437.rows[{idx}] bad len")
        low = parse_int_str(row[0], "chord.low")
        high = parse_int_str(row[1], "chord.high")
        cnt = parse_int_str(row[2], "chord.cnt")
        hw = parse_int_str(row[3], "chord.hw")
        req(0 < low <= high <= span and cnt > 0, f"Invalid chord row bounds at {idx}")
        req(0 <= hw <= cnt * (high - low), f"Invalid chord high_weight at {idx}")
        h_chords.update(f"{low},{high},{cnt},{hw}\n".encode("ascii"))
        a = Fraction(low, span)
        b = Fraction(high, span)
        right = Fraction(hw, high - low) if high > low else Fraction(0)
        left_w = cnt - right
        if left_w:
            weights[a] = weights.get(a, Fraction(0)) + left_w
        if right:
            weights[b] = weights.get(b, Fraction(0)) + right
        total_count += cnt
    req(total_count == 3645 * 3645, f"Chord vertex count {total_count} != 3645^2")
    got_sha = h_chords.hexdigest()
    req(got_sha == PIN_CHORDS_437_SHA256, f"chords_437 canonical SHA-256 pin mismatch: got {got_sha}")
    return list(weights.items())


def verify_binary_module(bin_obj):
    req(isinstance(bin_obj, dict), "binary must be object")
    for k in ("depth", "expected_edge_count", "span", "dfa_states", "leaves"):
        req(k in bin_obj, f"binary missing '{k}'")
    depth = parse_exact_int(bin_obj["depth"], "binary.depth")
    req(1 <= depth <= 40, "binary.depth out of range")
    exp_edges = parse_exact_int(bin_obj["expected_edge_count"], "binary.expected_edge_count")
    span = parse_int_str(bin_obj["span"], "binary.span")
    req(span > 0, "binary.span <= 0")
    states = bin_obj["dfa_states"]
    req(isinstance(states, list) and len(states) >= 2, "binary.dfa_states invalid")

    def windows(st):
        req(isinstance(st, dict) and "windows" in st and "branches" in st, "DFA state malformed")
        w = st["windows"]
        req(isinstance(w, list) and len(w) == 5, "DFA windows bad len")
        a, b, c, d, q = [parse_exact_int(x, "dfa.win") for x in w]
        req(q > 0, "DFA window denom <= 0")
        return [None if l < 0 else (Fraction(l, q), Fraction(r, q)) for l, r in ((a, b), (c, d))]

    def original_words(d_lim):
        stops = []
        remaining = []

        def walk(j, k, u, v):
            req(0 <= j < len(states), "DFA child index out of range")
            st = states[j]
            present = [p for p, w in enumerate(windows(st)) if w is not None]
            if len(present) == 1:
                brs = st["branches"]
                req(isinstance(brs, list) and len(brs) >= 1, "DFA stop branches empty")
                r_set = set()
                for br in brs:
                    req(isinstance(br, dict) and "r" in br and "child" in br, "DFA stop branch malformed")
                    r_set.add(parse_exact_int(br["r"], "br.r"))
                    req(parse_exact_int(br["child"], "br.child") == 1, "Binary stop branch child != 1")
                req(r_set == {present[0], present[0] + 2}, "Binary state branch parity mismatch")
                stops.append((k, (u + v * present[0]) % (2 * (4 ** k))))
            elif k == d_lim:
                remaining.append(j)
            else:
                brs = st["branches"]
                req(isinstance(brs, list), "DFA branches must be list")
                for br in brs:
                    req(isinstance(br, dict) and "child" in br and "r" in br and "swap" in br and "reflect" in br, "DFA branch malformed")
                    ch = parse_exact_int(br["child"], "br.child")
                    r_v = parse_exact_int(br["r"], "br.r")
                    sw = parse_exact_int(br["swap"], "br.swap")
                    rf = parse_exact_int(br["reflect"], "br.reflect")
                    req(sw in (0, 1), "br.swap must be 0 or 1")
                    req(rf in (0, 1), "br.reflect must be 0 or 1")
                    walk(ch, k + 1, u + v * (r_v + 4 * sw), v * 4 * (1 - 2 * rf))

        walk(1, 0, 0, 1)
        return set(stops), Counter(remaining)

    known, remaining = original_words(depth)
    known1, remaining1 = original_words(depth + 1)
    req(remaining == remaining1 and len(known1) > len(known), "Binary DFA dictionary completeness/stationarity failed")

    raw_leaves = bin_obj["leaves"]
    req(isinstance(raw_leaves, list) and len(raw_leaves) == len(known), "Binary leaf count mismatch")
    leaves = []
    actual = set()
    for idx, lv in enumerate(raw_leaves):
        req(isinstance(lv, list) and len(lv) == 4, f"binary.leaves[{idx}] bad len")
        k = parse_exact_int(lv[0], "leaf.k")
        r = parse_int_str(lv[1], "leaf.r")
        s_i = parse_int_str(lv[2], "leaf.start")
        w_i = parse_int_str(lv[3], "leaf.width")
        req(1 <= k <= depth, f"Leaf k out of [1, {depth}]")
        req(0 <= r < 2 * (4 ** k), "Leaf r out of range")
        req(0 <= s_i and w_i > 0 and s_i + w_i <= span, "Leaf interval out of [0, span]")
        actual.add((k, r))
        leaves.append((k, r, s_i, w_i))
    req(len(actual) == len(leaves) and actual == known, "Binary leaf set != DFA stopping words")

    # Sort by endpoint s_i + w_i and exhaustively check ALL ordered pairs!
    leaves.sort(key=lambda h: h[2] + h[3])
    edge_count = 0
    for i, (k, r, t_i, w_i) in enumerate(leaves):
        end_i = t_i + w_i
        for j, (l, s, u_j, _v) in enumerate(leaves):
            if i == j:
                continue
            m = k if k < l else l
            mod = 2 * (4 ** m)
            delta = (s - r) % mod
            req(delta % (4 ** m) != 0, "Binary leaf residue collision")
            val = (delta & -delta).bit_length() - 1
            if (val % 2 == 0) and (((delta >> val) % 8) == 1):
                req(end_i <= u_j and i < j, f"Binary 2-adic precedence failed for ({i}, {j})")
                edge_count += 1
    req(edge_count == exp_edges, f"Binary edge count {edge_count} != expected {exp_edges}")
    return [(k, r, Fraction(s_i, span), Fraction(w_i, span)) for k, r, s_i, w_i in leaves], edge_count


# ---------------------------------------------------------------------------
# Main Certificate Verification
# ---------------------------------------------------------------------------
def verify_cert_dict(cert, precomp=None, lp_cache=None):
    req(isinstance(cert, dict), "Certificate must be JSON object")
    for k in ("schema", "claimed_bound_exact", "budget_den", "budgets_num",
              "prime_chains", "q215", "chords_437", "binary"):
        req(k in cert, f"Missing required top-level key '{k}'")
    req(cert["schema"] == "teorth_c4b_lb_depth32_v1", "Unexpected schema")

    alpha = parse_exact_rat(cert["claimed_bound_exact"], "claimed_bound_exact")
    req(Fraction(1, 2) < alpha < Fraction(1, 1), "alpha must lie in (1/2, 1)")
    # EXPLICIT LIVE SOTA GATE: strictly beat [Tir2026-4b] = 303230586217/400000000000
    req(alpha > LIVE_SOTA, f"Live SOTA gate failed: {alpha} <= {LIVE_SOTA}")

    den = parse_int_str(cert["budget_den"], "budget_den")
    req(den > 0, "budget_den <= 0")
    raw_b = cert["budgets_num"]
    req(isinstance(raw_b, dict), "budgets_num must be object")
    expected_keys = {"3", "7", "11", "31", "59", "103", "5,43", "19,23", "binary"}
    req(set(raw_b.keys()) == expected_keys, "budgets_num keys mismatch")
    budgets = {}
    for bk in expected_keys:
        bn = parse_int_str(raw_b[bk], f"budgets_num[{bk}]")
        req(bn > 0, f"Nonpositive budget for {bk}")
        budgets[bk] = Fraction(bn, den)

    if precomp is None:
        chains = verify_paley_chains(cert["prime_chains"])
        widths_215 = verify_215_module(cert["q215"])
        chord_weights = verify_chords_437_module(cert["chords_437"])
        leaves_bin, bin_edges = verify_binary_module(cert["binary"])
        precomp = (chains, widths_215, chord_weights, leaves_bin, bin_edges)
    else:
        chains, widths_215, chord_weights, leaves_bin, bin_edges = precomp

    if lp_cache is None:
        log_bounds, power_lower = make_log_power_cache()
        lp_cache = (log_bounds, power_lower)
    else:
        log_bounds, power_lower = lp_cache

    c = 2 * alpha - 1
    req(c > 0, "c = 2*alpha - 1 <= 0")

    # 1. Six Paley prime chains
    for p, chain in chains:
        f_p = budgets[str(p)]
        req(f_p < 1, f"Paley budget f_{p} >= 1")
        lhs = log_bounds(Fraction(len(chain), 1))[0]
        target = c * log_bounds(Fraction(p, 1))[1]
        req((1 - f_p) * lhs > target, f"Paley chain {p} budget inequality failed")

    # 2. (5, 43) composite schedule
    f_215 = budgets["5,43"]
    req(f_215 < 1, "f_215 >= 1")
    mom_215 = Fraction(sum(power_lower(w, f_215) for w in widths_215), SCALE)
    req(log_bounds(mom_215)[0] > c * log_bounds(Fraction(215 ** 3, 1))[1], "(5,43) moment budget failed")

    # 3. (19, 23) doubled interleaved chord schedule
    f_437 = budgets["19,23"]
    req(f_437 < 1, "f_437 >= 1")
    acc_437 = 0
    for pt_w, mult_w in chord_weights:
        prod = mult_w * power_lower(pt_w, f_437)
        acc_437 += prod.numerator // prod.denominator
    mom_437 = Fraction(acc_437, SCALE)
    base_437 = (19 ** 3 * 23 ** 2) ** 2
    req(log_bounds(mom_437)[0] > c * log_bounds(Fraction(base_437, 1))[1], "(19,23) moment budget failed")

    # 4. Binary depth-32 first-return dictionary
    f_bin = budgets["binary"]
    req(f_bin < 1, "f_bin >= 1")
    base_4 = Fraction(power_lower(Fraction(1, 4), alpha), SCALE)
    val_bin = Fraction(0)
    for k, _, _, w in leaves_bin:
        pw32 = Fraction(power_lower(w, f_bin * Fraction(1, 32)), SCALE) ** 32
        val_bin += 2 * (base_4 ** (k + 1)) * pw32
    req(val_bin > 1, f"Binary return moment <= 1: {val_bin}")

    # 5. Strict budget sum > alpha
    surplus = sum(budgets.values()) - alpha
    req(surplus > 0, f"Budget sum <= alpha: surplus={surplus}")

    return {
        "alpha": alpha,
        "surplus": surplus,
        "bin_leaves": len(leaves_bin),
        "bin_edges": bin_edges,
        "val_bin": val_bin,
        "precomp": precomp,
        "lp_cache": lp_cache,
    }


def frac_to_dec(fr, digits=14):
    sc = 10 ** digits
    v = (fr.numerator * sc) // fr.denominator
    s = str(v)
    if len(s) <= digits:
        s = "0" * (digits - len(s) + 1) + s
    return s[:-digits] + "." + s[-digits:]


# ---------------------------------------------------------------------------
# 14 Built-In Adversarial Negative Controls
# ---------------------------------------------------------------------------
def run_negative_controls(base_cert, precomp, lp_cache):
    passed = 0

    def expect_reject(name, fn):
        nonlocal passed
        try:
            fn()
        except CertRejectError:
            passed += 1
            return
        raise CertRejectError(f"Negative control {name} unexpectedly PASSED!")

    # Parser controls (NC01..NC03)
    expect_reject("NC01_float_literal", lambda: parse_strict_json('{"alpha": 0.758}'))
    expect_reject("NC02_dup_key", lambda: parse_strict_json('{"a": {"x": 1, "x": 2}}'))
    expect_reject("NC03_invalid_unicode", lambda: parse_strict_json('{"a": "\\uZZZZ"}'))

    def mut_budget(fn):
        c = dict(base_cert)
        c["budgets_num"] = dict(base_cert["budgets_num"])
        fn(c)
        verify_cert_dict(c, precomp=precomp, lp_cache=lp_cache)

    # NC04: SOTA equal rejected
    expect_reject("NC04_sota_equal", lambda: mut_budget(
        lambda c: c.__setitem__("claimed_bound_exact", f"{LIVE_SOTA_NUM}/{LIVE_SOTA_DEN}")
    ))

    # NC05: Inflate alpha above budget sum
    expect_reject("NC05_alpha_above_sum", lambda: mut_budget(
        lambda c: c.__setitem__("claimed_bound_exact", "7580764656/10000000000")
    ))

    # NC06: Inflate Paley prime 3 budget past log bound
    expect_reject("NC06_paley3_budget_fail", lambda: mut_budget(
        lambda c: c["budgets_num"].__setitem__("3", str(int(c["budgets_num"]["3"]) + 10000))
    ))

    # NC07: Inflate (5,43) budget past power moment
    expect_reject("NC07_215_budget_fail", lambda: mut_budget(
        lambda c: c["budgets_num"].__setitem__("5,43", str(int(c["budgets_num"]["5,43"]) + 10000))
    ))

    # NC08: Inflate (19,23) budget past chord moment
    expect_reject("NC08_437_budget_fail", lambda: mut_budget(
        lambda c: c["budgets_num"].__setitem__("19,23", str(int(c["budgets_num"]["19,23"]) + 10000))
    ))

    # NC09: Inflate binary depth-32 budget past return moment
    expect_reject("NC09_binary_budget_fail", lambda: mut_budget(
        lambda c: c["budgets_num"].__setitem__("binary", str(int(c["budgets_num"]["binary"]) + 10000))
    ))

    # NC10: Nonpositive budget rejected
    expect_reject("NC10_nonpos_budget", lambda: mut_budget(
        lambda c: c["budgets_num"].__setitem__("103", "0")
    ))

    # NC11: Corrupt Paley chain forward difference (directly test verify_paley_chains)
    def nc11():
        ch = copy.deepcopy(base_cert["prime_chains"])
        ch[1][1][1] = 3  # 3 - 0 = 3 is a QNR mod 7!
        verify_paley_chains(ch)
    expect_reject("NC11_paley_qnr_fail", nc11)

    # NC12: Corrupt (19,23) chord total vertex count
    def nc12():
        co = dict(base_cert["chords_437"])
        co["rows"] = list(base_cert["chords_437"]["rows"][:-1])
        verify_chords_437_module(co)
    expect_reject("NC12_chord_count_fail", nc12)

    # NC13: Corrupt binary depth-32 leaf 2-adic precedence (shift leaf 0 start past end)
    def nc13():
        bo = dict(base_cert["binary"])
        bo["leaves"] = [list(x) for x in base_cert["binary"]["leaves"]]
        bo["leaves"][0][2] = str(int(bo["span"]) - int(bo["leaves"][0][3]))
        verify_binary_module(bo)
    expect_reject("NC13_binary_precedence_fail", nc13)

    # NC14: Drop one binary leaf (breaks DFA completeness)
    def nc14():
        bo = dict(base_cert["binary"])
        bo["leaves"] = list(base_cert["binary"]["leaves"][:-1])
        verify_binary_module(bo)
    expect_reject("NC14_binary_completeness_fail", nc14)

    # NC15: Forged 1-row chords_437 summing to 3645^2 rejected by SHA-256 pin (DEF-THETA-C4B-01 / P22)
    def nc15():
        co = {
            "span": "10",
            "expected_total_count": str(3645 * 3645),
            "rows": [["10", "10", str(3645 * 3645), "0"]],
        }
        verify_chords_437_module(co)
    expect_reject("NC15_forged_chords437_pin", nc15)

    # NC16: Length-4 (5,43) word rejected under 215^3 modulus (DEF-THETA-C4B-02 / P23)
    def nc16():
        qo = dict(base_cert["q215"])
        pts = list(base_cert["q215"]["points"])
        pts[0] = [list(pts[0][0]) + [0], list(pts[0][1]) + [0]]
        qo["points"] = pts
        verify_215_module(qo)
    expect_reject("NC16_q215_word_len4", nc16)

    # NC17: Large Int64 prime p = 2^63 - 25 rejected immediately by Paley whitelist (DEF-THETA-C4B-03 / P24b)
    def nc17():
        ch = copy.deepcopy(base_cert["prime_chains"])
        ch[5] = [9223372036854775783, [0, 1]]
        verify_paley_chains(ch)
    expect_reject("NC17_paley_int64_prime_whitelist", nc17)

    # NC18: Non-ASCII Unicode digits rejected cleanly (DEF-THETA-PARSER-01)
    expect_reject("NC18_non_ascii_digits", lambda: parse_int_str("\u0661\u0662", "nc18"))

    return passed


def main():
    t0 = time.perf_counter()
    default_cert = Path(__file__).resolve().parent / "c4b_lb_cert.json"
    skip_nc = False
    cert_path = default_cert
    for a in sys.argv[1:]:
        if a == "--no-nc":
            skip_nc = True
        else:
            cert_path = Path(a)

    try:
        req(cert_path.is_file(), f"Certificate file not found: {cert_path}")
        raw_bytes = cert_path.read_bytes()
        sha = hashlib.sha256(raw_bytes).hexdigest()
        try:
            raw_text = raw_bytes.decode("utf-8")
        except UnicodeDecodeError as exc:
            raise CertRejectError(f"Invalid UTF-8: {exc}")
        cert = parse_strict_json(raw_text)
        res = verify_cert_dict(cert)
        nc_count = 0 if skip_nc else run_negative_controls(cert, res["precomp"], res["lp_cache"])
        dt_ms = int((time.perf_counter() - t0) * 1000)
        print(f"CERT_SHA256={sha}")
        print(f"CLAIMED_ALPHA_EXACT={res['alpha']}")
        print(f"CLAIMED_ALPHA_DECIMAL={frac_to_dec(res['alpha'], 14)}")
        print(f"BUDGET_SURPLUS_EXACT={res['surplus']}")
        print(f"BINARY_DEPTH32_LEAVES={res['bin_leaves']}")
        print(f"BINARY_DEPTH32_EDGES={res['bin_edges']}")
        print(f"BINARY_MOMENT_DECIMAL={frac_to_dec(res['val_bin'], 14)}")
        print(f"LIVE_SOTA_BEATEN={LIVE_SOTA}")
        print(f"BUILTIN_NCS_REJECTED={nc_count}/18")
        print(f"ELAPSED_MS={dt_ms}")
        print("VERIFIED: C_4b_LB PASS")
        return 0
    except CertRejectError as exc:
        print(f"REJECTED: {exc}")
        return 1
    except Exception as exc:
        print(f"REJECTED: unexpected error: {type(exc).__name__}: {exc}")
        return 1


if __name__ == "__main__":
    sys.exit(main())
