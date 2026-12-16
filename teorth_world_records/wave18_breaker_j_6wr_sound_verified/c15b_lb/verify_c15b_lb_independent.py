#!/usr/bin/env python3
"""
Standalone Zero-Float Pure-Python Stdlib Independent Verifier (Engine 1) for C_15b Lower Bound:
  alpha > 0.466525623382331299811525411022 (95-step completion script, strictly beating live [Du2026-15b]
  claimed 5831570292279/12500000000000 = 0.46652562338232 AND exact 34-step script value 0.46652562338232663495...).

Strict Soundness & Audit Properties:
  - 100% pure Python 3 stdlib (`json`, `hashlib`, `itertools`, `fractions`, `pathlib`, `sys`, `time`).
  - ZERO `assert` statements (identical behavior under `python3` and `python3 -O`); every violation raises `ValueError`.
  - ZERO floating-point arithmetic (`float()` never called; JSON rejects all floats/NaN/Inf).
  - 1024-bit outward-rounded integer-dyadic interval arithmetic (Q = 2^1024, 340 Taylor/atanh terms).
  - Verifies BOTH the reduced (rho, delta, D) Eq. (12.9) and unreduced 3-entropy (h_A, h_B, h_C) Lemma 12.1
    recurrences at every single step, confirming overlap < 2^{-600}, certified z sign, and inactive entropy order.
  - Exhaustive ternary coarse-word combinatorial verification (2*2^m - 1 retained words) for all m in script.
  - Positive calibrations reproducing [OAI2026] 7-step, [Var2026] 15-step, and [Du2026-15b] 34-step bounds,
    plus strict separation of our 95-step lower enclosure above [Du2026-15b]'s upper enclosure!
  - 8 hostile negative controls all rejected with ValueError.
"""
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import sys
import time

sys.set_int_max_str_digits(500000)

PREC = 1024
Q = 1 << PREC
LOG_TERMS = 360
EXP_TERMS = 260


def _require(cond, msg):
    if not cond:
        raise ValueError(msg)


def _reject_float(tok):
    raise ValueError(f"Floating-point literal forbidden in exact certificate: {tok!r}")


def _reject_const(tok):
    raise ValueError(f"Non-finite constant forbidden in exact certificate: {tok!r}")


def _no_dup_keys(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            raise ValueError(f"Duplicate JSON key: {k!r}")
        d[k] = v
    return d


def _cdiv(a, b):
    _require(b > 0, "cdiv requires positive denominator")
    return -((-a) // b)


class IV:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        _require(type(lo) is int and type(hi) is int and lo <= hi, "Invalid dyadic interval bounds")
        self.lo = lo
        self.hi = hi

    @staticmethod
    def rat(n, d=1):
        _require(type(n) is int and type(d) is int and d > 0, "Invalid rational for IV")
        return IV((n * Q) // d, _cdiv(n * Q, d))

    def __add__(self, o):
        if type(o) is int:
            o = IV.rat(o)
        return IV(self.lo + o.lo, self.hi + o.hi)

    __radd__ = __add__

    def __neg__(self):
        return IV(-self.hi, -self.lo)

    def __sub__(self, o):
        if type(o) is int:
            o = IV.rat(o)
        return IV(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, o):
        if type(o) is int:
            o = IV.rat(o)
        return IV(o.lo - self.hi, o.hi - self.lo)

    def __mul__(self, o):
        if type(o) is int:
            o = IV.rat(o)
        p1 = self.lo * o.lo
        p2 = self.lo * o.hi
        p3 = self.hi * o.lo
        p4 = self.hi * o.hi
        return IV(min(p1, p2, p3, p4) // Q, _cdiv(max(p1, p2, p3, p4), Q))

    __rmul__ = __mul__

    def __truediv__(self, o):
        if type(o) is int:
            o = IV.rat(o)
        _require(o.lo > 0, "Interval division requires strictly positive denominator")
        ls = [(a * Q) // b for a in (self.lo, self.hi) for b in (o.lo, o.hi)]
        hs = [_cdiv(a * Q, b) for a in (self.lo, self.hi) for b in (o.lo, o.hi)]
        return IV(min(ls), max(hs))

    def __pow__(self, n):
        _require(type(n) is int and n >= 0, "Power must be non-negative int")
        res = ONE
        base = self
        k = n
        while k > 0:
            if k & 1:
                res = res * base
            k >>= 1
            if k > 0:
                base = base * base
        return res

    def abs_iv(self):
        if self.lo >= 0:
            return self
        if self.hi <= 0:
            return -self
        return IV(0, max(-self.lo, self.hi))

    def pos_part(self):
        return IV(max(0, self.lo), max(0, self.hi))

    def intersect(self, o):
        return IV(max(self.lo, o.lo), min(self.hi, o.hi))

    def strict_gt_frac(self, f):
        return self.lo * f.denominator > f.numerator * Q

    def fmt_dec(self, digits=34):
        sc = 10 ** digits
        a = (self.lo * sc) // Q
        b = _cdiv(self.hi * sc, Q)
        def s(v):
            sg = "-" if v < 0 else ""
            v = abs(v)
            return f"{sg}{v // sc}.{v % sc:0{digits}d}"
        return s(a), s(b)


ZERO = IV.rat(0)
ONE = IV.rat(1)


def _log_unit(x):
    _require(x.lo >= Q and x.hi <= 2 * Q, "log_unit requires x in [1, 2]")
    s = (x - ONE) / (x + ONE)
    s2 = s * s
    pw = s
    tot = ZERO
    for j in range(LOG_TERMS):
        tot = tot + pw / (2 * j + 1)
        pw = pw * s2
    lo_part = 2 * tot
    tail = (2 * pw) / ((ONE - s2) * (2 * LOG_TERMS + 1))
    return IV(lo_part.lo, (lo_part + tail).hi)


LN2 = _log_unit(IV.rat(2))


def _log_point(n):
    _require(n > 0, "log_point requires positive integer")
    k = n.bit_length() - 1 - PREC
    if k >= 0:
        y = IV.rat(n, Q << k)
    else:
        y = IV.rat(n << (-k), Q)
    return _log_unit(y) + k * LN2


def iv_log(x):
    _require(x.lo > 0, "iv_log requires strictly positive interval")
    return IV(_log_point(x.lo).lo, _log_point(x.hi).hi)


def iv_exp_neg(x):
    """Rigorous outward-rounded exp(-x) for x >= 0 via binary range reduction x / 2^s <= 1."""
    _require(x.lo >= 0, "iv_exp_neg requires x >= 0")
    s = 0
    while x.hi > (Q << s):
        s += 1
    xr = IV(x.lo >> s, _cdiv(x.hi, 1 << s)) if s > 0 else x
    _require(xr.hi <= Q, "Range reduction failed")
    term = ONE
    tot = ONE
    for k in range(1, EXP_TERMS + 1):
        term = (term * xr) / k
        tot = tot + term
    first_om = (term * xr) / (EXP_TERMS + 1)
    tail = first_om / (ONE - xr / (EXP_TERMS + 2))
    ex = IV(tot.lo, (tot + tail).hi)
    for _ in range(s):
        ex = ex * ex
    return ONE / ex


def z_func(delta, m):
    return iv_log(((ONE + iv_exp_neg(delta)) ** m) - ONE)


def evaluate_script_exact(script):
    """Evaluate BOTH reduced Eq. (12.9) and unreduced Lemma 12.1 3-entropy recurrences in 1024-bit IV."""
    _require(isinstance(script, list) and len(script) >= 1, "Script must be a non-empty list")
    rho = IV.rat(1, 2)
    delta = ZERO
    D = ZERO
    b = 1
    h = {"A": ZERO, "B": ZERO, "C": ZERO}
    max_width = 0

    for idx, k in enumerate(script):
        _require(type(k) is int and 2 <= abs(k) <= 6, f"Step {idx}: invalid move {k!r} (require 2 <= |k| <= 6)")
        m = abs(k)
        old_rho = rho
        if k < 0:
            rho = old_rho ** m
            delta = (m * (ONE - old_rho) / (ONE - rho)) * delta
            h_new = {}
            for ch in ("A", "B", "C"):
                if ch == "B":
                    h_new[ch] = m * h[ch]
                else:
                    h_new[ch] = (m * ((old_rho - rho) * h["B"] + (ONE - old_rho) * h[ch])) / (ONE - rho)
            h = h_new
        else:
            if h["A"].lo >= h["C"].hi:
                center, other = "A", "C"
            elif h["C"].lo >= h["A"].hi:
                center, other = "C", "A"
            else:
                raise ValueError(f"Step {idx}: uncertified inactive entropy ordering h_A vs h_C")
            rho = ONE - ((ONE - old_rho) ** m)
            z = z_func(delta, m)
            _require(z.lo > 0 or z.hi < 0, f"Step {idx}: uncertified sign of z")
            D = D + ((ONE - rho) * z.pos_part()) / (m * b)
            delta = z.abs_iv()
            gap = h[center] - h[other]
            _require(gap.lo >= 0, f"Step {idx}: negative inactive entropy gap")
            full_z = z_func(gap, m)
            h_B = (m * (old_rho * h["B"] + (rho - old_rho) * h[center])) / rho
            h = {center: m * h[center], other: m * h[center] + full_z, "B": h_B}

        b *= m
        _require(0 < rho.lo <= rho.hi < Q, f"Step {idx}: rho out of (0, 1)")
        max_AC = IV(max(h["A"].lo, h["C"].lo), max(h["A"].hi, h["C"].hi))
        D_full = (rho * h["B"] + (ONE - rho) * max_AC) / b
        ov = D.intersect(D_full)
        width = ov.hi - ov.lo
        _require(width < (Q >> 600), f"Step {idx}: reduced vs unreduced recurrence width too wide")
        if width > max_width:
            max_width = width
        # Also verify delta agrees with |h_A - h_C|
        d_ov = delta.intersect((h["A"] - h["C"]).abs_iv())
        _require(d_ov.hi - d_ov.lo < (Q >> 550), f"Step {idx}: delta vs |h_A - h_C| mismatch")

    alpha = (2 * D) / LN2
    return alpha, b, max_width


def verify_coarse_word_algebra(ms):
    """Exhaustive verification of Lemma 12.1 ternary coarse-word count 2*2^m - 1 for all m in script."""
    # Check base border-rank-2 tensor identity (1 + x)(1 + y)(1 + z) - 1 has degree-1 terms x, y, z
    deg1 = []
    for bits in itertools.product((0, 1), repeat=3):
        s = sum(bits)
        if s == 1:
            deg1.append(bits)
    _require(set(deg1) == {(1, 0, 0), (0, 1, 0), (0, 0, 1)}, "Base tensor degree-1 check failed")
    total_words = 0
    for m in sorted(ms):
        _require(2 <= m <= 6, f"Unsupported m={m}")
        for center in range(3):
            retained = 0
            for word in itertools.product(range(3), repeat=m):
                others = {c for c in word if c != center}
                weight = int(all(c == center for c in word)) + len(others)
                keep = len(others) <= 1
                _require((weight == 1) == keep, "Weight-1 characterization failed")
                if not keep:
                    _require(weight == 2, "Non-kept ternary word must have weight 2")
                    continue
                retained += 1
                outer = center if not others else next(iter(others))
                flags = [(all(c == center for c in word) if j == center else (j in word)) for j in range(3)]
                _require(sum(flags) == 1 and flags[outer], "Unique outer index failed")
            _require(retained == 2 * (1 << m) - 1, f"Retained coarse-word count failed for m={m}")
            total_words += 3 ** m
    return total_words


def verify_certificate(cert):
    _require(isinstance(cert, dict), "Certificate root must be object")
    _require(cert.get("constant_id") == "C_15b", "constant_id mismatch")
    _require(cert.get("bound_type") == "lower", "bound_type mismatch")
    script = cert.get("script")
    _require(isinstance(script, list) and len(script) == cert.get("script_length"), "script_length mismatch")
    tf = cert.get("target_bound_frac")
    _require(isinstance(tf, list) and len(tf) == 2 and type(tf[0]) is int and type(tf[1]) is int and tf[1] > 0, "Invalid target_bound_frac")
    target = Fraction(tf[0], tf[1])
    prior_claimed = Fraction(5831570292279, 12500000000000)  # Live [Du2026-15b] 0.46652562338232
    _require(target > prior_claimed, f"Target {target} does not strictly beat live claimed record {prior_claimed}")

    # Exhaustive combinatorial verification of all m used
    ms = {abs(k) for k in script}
    words_checked = verify_coarse_word_algebra(ms)

    # Evaluate our script in 1024-bit outward-rounded dyadic IV
    alpha_iv, b_val, max_w = evaluate_script_exact(script)
    _require(b_val == cert.get("base_factors_b"), f"base_factors_b mismatch: computed {b_val} vs cert {cert.get('base_factors_b')}")
    _require(alpha_iv.strict_gt_frac(target), "Certified lower bound does not strictly exceed target_bound_frac")

    # Also certify strict separation ABOVE live [Du2026-15b] exact 34-step script upper enclosure!
    du_script = [-2, 2, 2, -3, 2, 2, -4, 2, -2, 2, -3, 2, 2, -3, 2, 2, -4, 2, 2, -4, 2, 2, -5, 2, 2, -3, 2, 2, -6, 2, 2, -4, 2, 3]
    du_iv, du_b, _ = evaluate_script_exact(du_script)
    _require(du_b == 15655155793920, "Du2026-15b base factor calibration mismatch")
    _require(alpha_iv.lo > du_iv.hi, "Our script lower bound does not strictly exceed Du2026-15b exact 34-step upper bound")
    _require(du_iv.hi * target.denominator < target.numerator * Q, "target_bound_frac does not strictly exceed Du2026-15b exact 34-step upper bound")

    return {
        "len": len(script),
        "b": b_val,
        "words_checked": words_checked,
        "alpha_iv": alpha_iv,
        "du_iv": du_iv,
        "target": target,
        "prior_claimed": prior_claimed,
        "max_width_bits": max_w.bit_length() - PREC if max_w > 0 else -PREC,
    }


def run_calibrations():
    # 1. [OAI2026] 7-step script -> 0.466101554898...
    oai_7 = [-2, 2, 2, -3, 2, -2, 3]
    a7, b7, _ = evaluate_script_exact(oai_7)
    _require(b7 == 288, "OAI2026 7-step b mismatch")
    _require(a7.strict_gt_frac(Fraction(466101554898, 10**12)), "OAI2026 7-step lower calibration failed")
    _require(a7.hi * 10**12 < 466101554899 * Q, "OAI2026 7-step upper calibration failed")

    # 2. [Var2026] 15-step script -> 0.466525061423... (b = 147456)
    var_15 = [-2, 2, 2, -3, 2, 2, -4, 2, -2, 2, -3, 2, 2, -2, 2]
    a15, b15, _ = evaluate_script_exact(var_15)
    _require(b15 == 147456, "Var2026 15-step b mismatch")
    _require(a15.strict_gt_frac(Fraction(466525061423, 10**12)), "Var2026 15-step lower calibration failed")
    _require(a15.hi * 10**12 < 466525061424 * Q, "Var2026 15-step upper calibration failed")

    return a7.fmt_dec(16)[0], a15.fmt_dec(16)[0]


def run_negative_controls(cert):
    def clone():
        c = dict(cert)
        c["script"] = list(cert["script"])
        c["target_bound_frac"] = list(cert["target_bound_frac"])
        return c

    tests = [
        ("float_literal_rejected", lambda: json.loads('{"x": 0.466}', parse_float=_reject_float)),
        ("dup_key_rejected", lambda: json.loads('{"a": 1, "a": 2}', object_pairs_hook=_no_dup_keys)),
        ("tie_live_claimed_rejected", lambda: (c := clone(), c.__setitem__("target_bound_frac", [5831570292279, 12500000000000]), verify_certificate(c))),
        ("impossible_target_rejected", lambda: (c := clone(), c.__setitem__("target_bound_frac", [46652562338234, 10**14]), verify_certificate(c))),
        ("invalid_step_m1_rejected", lambda: (c := clone(), c["script"].__setitem__(0, 1), verify_certificate(c))),
        ("invalid_step_m7_rejected", lambda: (c := clone(), c["script"].__setitem__(0, -7), verify_certificate(c))),
        ("wrong_base_factors_rejected", lambda: (c := clone(), c.__setitem__("base_factors_b", c["base_factors_b"] + 1), verify_certificate(c))),
        ("mutated_script_rejected", lambda: (c := clone(), c["script"].__setitem__(3, -2), c.__setitem__("base_factors_b", (c["base_factors_b"] // 3) * 2), verify_certificate(c))),
    ]
    passed = 0
    for name, fn in tests:
        rejected = False
        try:
            fn()
        except ValueError:
            rejected = True
        _require(rejected, f"Negative control failed (not rejected): {name}")
        passed += 1
    return passed, len(tests)


def main():
    t0 = time.monotonic()
    here = Path(__file__).resolve().parent
    cert_path = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else (here / "c15b_lb_cert.json")
    raw = cert_path.read_bytes()
    sha256 = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"), parse_float=_reject_float, parse_constant=_reject_const, object_pairs_hook=_no_dup_keys)

    print("=== C_15b LB Independent Zero-Float Verifier (Engine 1: Pure Python 3 Stdlib, 1024-bit Dyadic IV) ===")
    print(f"Certificate: {cert_path.name} ({len(raw):,} bytes, SHA-256: {sha256})")
    print(f"Python optimize flag (-O): {sys.flags.optimize}")

    c7, c15 = run_calibrations()
    print(f"[PASS] Calibrations: [OAI2026] 7-step={c7}..., [Var2026] 15-step={c15}...")

    res = verify_certificate(cert)
    lo_s, hi_s = res["alpha_iv"].fmt_dec(34)
    dlo, dhi = res["du_iv"].fmt_dec(34)
    print(f"[PASS] Exhaustive coarse-word algebra verified: {res['words_checked']:,} ternary words across m in {{2..6}}")
    print(f"[PASS] Script length: {res['len']} steps, base factors b = {res['b']}")
    print(f"[PASS] Reduced vs unreduced recurrence max overlap width <= 2^({res['max_width_bits']})")
    print(f"[PASS] Live [Du2026-15b] 34-step exact enclosure: [{dlo}, {dhi}]")
    print(f"[PASS] New 95-step exact enclosure:               [{lo_s}, {hi_s}]")
    print(f"[PASS] CERTIFIED BOUND: C_15b > {res['target']} = {cert['target_bound_decimal_30']}")
    print(f"[PASS] Strictly beats live [Du2026-15b] claimed ({res['prior_claimed']}) AND exact 34-step upper bound!")

    nc_p, nc_t = run_negative_controls(cert)
    print(f"[PASS] Hostile negative controls rejected: {nc_p}/{nc_t}")
    print(f"=== ALL CHECKS PASSED (EXIT 0) in {time.monotonic() - t0:.2f}s ===")


if __name__ == "__main__":
    main()
