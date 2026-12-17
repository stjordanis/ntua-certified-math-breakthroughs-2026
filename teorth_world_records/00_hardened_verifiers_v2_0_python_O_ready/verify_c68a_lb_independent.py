"""
Engine 1 Independent Zero-Float Verifier for WR #63: C_68a LB (Korenblum's Constant).
100% pure Python stdlib, ZERO float literals, ZERO float(), ZERO ast.Assert, ZERO external deps.

Mathematical theorem verified (Tier 2 modulo published [Wik2026b] Theorems 1.2, 4.6, 5.1 & Lemma 6.1):
  Given exact rational parameters 0 < c < 1, q = c^2 < R < r1 < r2 < 1, finite positive atomic
  measures mu_rad = sum_i w_i delta_{t_i} (t_i in [q, R], w_i > 0, with w_R = sum_{t_i=R} w_i > 0)
  and nu_ker = sum_j v_j delta_{s_j} (s_j > 0, v_j > 0), with:
    tau(k)    = R^{k+1} / (k+1),
    nu_hat(k) = sum_j v_j (1 + s_j) / (1 + s_j q^{-k}) = sum_j v_j (1 + s_j) q^k / (q^k + s_j),
    J(k)      = int_R^1 r^k (1 - beta_c(r)) dr >= g_R int_R^1 r^k (1 - r) dr,
    phi_q(x)  = prod_{m>=0} (1 - x q^m)/(1 + x q^m),  kappa = phi_q(c)^2,
    sigma(t)  = kappa ((1-t)/(1+t)) phi_q(q t) phi_q(q/t),  beta_c(t) = (1 - sigma(t))/(1 + sigma(t)),
    k_R       = (kappa/2) phi_q(q R) phi_q(q/R),  g_R = 2 k_R / (1 + k_R (1 - R)),
  if for EVERY integer k >= 0 BOTH:
    (A) sum_i w_i t_i^k + nu_hat(k) > tau(k), and
    (B) tau(k) + J(k) > sum_i w_i beta_c(t_i) t_i^k + nu_hat(k),
  then Korenblum's Bergman-space domination constant satisfies C_68a >= c.

Exact 5-stage zero-float verification (200-bit exact outward-rounded non-negative Dyadic(m, e)):
  Stage 1: Every integer 0 <= k < k_cut checked directly in exact Dyadic interval arithmetic.
  Stage 2: Gap-free partition blocks_A of [k_cut, k_A - 1] checked via exact Rolle/chord C^2 bound
           on g_A(x) = (x+1) sum_i w_i (t_i/R)^x - R > 0.
  Stage 3: Gap-free partition blocks_B of [k_cut, k_B - 1] checked via exact Rolle/chord C^2 bound
           on g_B(x) = R + (x+1) G_R int_R^1 (r/R)^x (1-r) dr - (x+1) sum_i w_i beta_i^hi (t_i/R)^x
                     - (x+1) C_nu^hi (q/R)^x > 0 (where G_R = g_R^lo <= g_R is a fixed constant).
  Stage 4: Exact Fraction Tail A: w_R * (k_A + 1) > R => Condition (A) holds for ALL k >= k_A.
  Stage 5: Exact Dyadic Tail B: G_R * (1 - r2) * (r2 - r1) > sum_i w_i (t_i/r1)^{k_B}
           + C_nu^hi (q/r1)^{k_B} => Condition (B) holds for ALL k >= k_B (since t_i/r1, q/r1 < 1).
  Stage 6: 14 built-in adversarial negative controls (all must raise CertRejectError).
"""
import copy
import json
import sys
import time
from fractions import Fraction
from pathlib import Path


class CertRejectError(Exception):
    """Explicit rejection exception (never uses assert)."""


def _reject_float(s):
    raise CertRejectError(f"JSON float literal rejected: {s!r}")


def _reject_constant(s):
    raise CertRejectError(f"JSON non-finite constant rejected: {s!r}")


def _no_dup_pairs(pairs):
    obj = {}
    for k, v in pairs:
        if k in obj:
            raise CertRejectError(f"Duplicate JSON key rejected: {k!r}")
        obj[k] = v
    return obj


def load_strict_json(raw_text: str):
    try:
        return json.loads(
            raw_text,
            parse_float=_reject_float,
            parse_constant=_reject_constant,
            object_pairs_hook=_no_dup_pairs,
        )
    except CertRejectError:
        raise
    except Exception as exc:
        raise CertRejectError(f"Invalid JSON syntax: {exc}") from exc


INT64_MIN = -(1 << 63)
INT64_MAX = (1 << 63) - 1
LIVE_SOTA_C68A_LB = Fraction(527550005, 1000000000)  # [Tir2026-68a]


def parse_exact_int(val, name: str, lo: int = INT64_MIN, hi: int = INT64_MAX) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise CertRejectError(f"Field {name} must be exact int, got {type(val).__name__}")
    if val < lo or val > hi:
        raise CertRejectError(f"Field {name}={val} out of exact range [{lo}, {hi}]")
    return val


def parse_exact_rat(val, name: str) -> Fraction:
    if not isinstance(val, str) or not val:
        raise CertRejectError(f"Field {name} must be rational string")
    if any(ch in val for ch in (".", "e", "E", " ", "\t", "\n", "\r")):
        raise CertRejectError(f"Field {name} contains forbidden float/whitespace syntax: {val!r}")
    parts = val.split("/")
    if len(parts) == 1:
        try:
            n = int(parts[0], 10)
        except Exception as exc:
            raise CertRejectError(f"Invalid integer rational {name}: {val!r}") from exc
        return Fraction(n, 1)
    if len(parts) == 2:
        try:
            n = int(parts[0], 10)
            d = int(parts[1], 10)
        except Exception as exc:
            raise CertRejectError(f"Invalid fraction {name}: {val!r}") from exc
        if d <= 0:
            raise CertRejectError(f"Non-positive denominator in {name}: {val!r}")
        return Fraction(n, d)
    raise CertRejectError(f"Malformed rational string in {name}: {val!r}")


# ==============================================================================
# Exact Non-Negative Dyadic Arithmetic: (m, e) represents m * 2^e (m >= 0, e: int)
# Outward-rounded, 200-bit mantissa precision, ZERO floats, ZERO huge shifts!
# ==============================================================================
DY_P = 200
DY_ZERO = (0, 0)
DY_ONE = (1, 0)
DY_TWO = (2, 0)


def dy_norm_dn(m: int, e: int, P: int = DY_P):
    if m <= 0:
        return DY_ZERO
    bl = m.bit_length()
    if bl > P:
        sh = bl - P
        return (m >> sh, e + sh)
    return (m, e)


def dy_norm_up(m: int, e: int, P: int = DY_P):
    if m <= 0:
        return DY_ZERO
    bl = m.bit_length()
    if bl > P:
        sh = bl - P
        return ((m + ((1 << sh) - 1)) >> sh, e + sh)
    return (m, e)


def dy_from_rat(num: int, den: int, P: int = DY_P):
    if num < 0 or den <= 0:
        raise CertRejectError(f"dy_from_rat requires num>=0, den>0, got {num}/{den}")
    if num == 0:
        return (DY_ZERO, DY_ZERO)
    e = num.bit_length() - den.bit_length() - P
    if e <= 0:
        ns, ds = num << (-e), den
    else:
        ns, ds = num, den << e
    return (dy_norm_dn(ns // ds, e, P), dy_norm_up((ns + ds - 1) // ds, e, P))


def dy_from_frac(f: Fraction, P: int = DY_P):
    return dy_from_rat(f.numerator, f.denominator, P)


def dy_cmp(a, b) -> int:
    m1, e1 = a
    m2, e2 = b
    if m1 == 0:
        return 0 if m2 == 0 else -1
    if m2 == 0:
        return 1
    t1 = m1.bit_length() + e1
    t2 = m2.bit_length() + e2
    if t1 != t2:
        return 1 if t1 > t2 else -1
    if e1 >= e2:
        v1, v2 = m1 << (e1 - e2), m2
    else:
        v1, v2 = m1, m2 << (e2 - e1)
    if v1 > v2:
        return 1
    if v1 < v2:
        return -1
    return 0


def dy_gt(a, b) -> bool:
    return dy_cmp(a, b) > 0


def dy_mul_dn(a, b, P: int = DY_P):
    if a[0] == 0 or b[0] == 0:
        return DY_ZERO
    return dy_norm_dn(a[0] * b[0], a[1] + b[1], P)


def dy_mul_up(a, b, P: int = DY_P):
    if a[0] == 0 or b[0] == 0:
        return DY_ZERO
    return dy_norm_up(a[0] * b[0], a[1] + b[1], P)


def dy_div_dn(a, b, P: int = DY_P):
    m1, e1 = a
    m2, e2 = b
    if m2 <= 0:
        raise CertRejectError("Division by zero in dy_div_dn")
    if m1 == 0:
        return DY_ZERO
    s = max(0, P + m2.bit_length() - m1.bit_length() + 2)
    return dy_norm_dn((m1 << s) // m2, e1 - e2 - s, P)


def dy_div_up(a, b, P: int = DY_P):
    m1, e1 = a
    m2, e2 = b
    if m2 <= 0:
        raise CertRejectError("Division by zero in dy_div_up")
    if m1 == 0:
        return DY_ZERO
    s = max(0, P + m2.bit_length() - m1.bit_length() + 2)
    return dy_norm_up(((m1 << s) + m2 - 1) // m2, e1 - e2 - s, P)


def dy_add_dn(a, b, P: int = DY_P):
    m1, e1 = a
    m2, e2 = b
    if m1 == 0:
        return dy_norm_dn(m2, e2, P)
    if m2 == 0:
        return dy_norm_dn(m1, e1, P)
    t1 = m1.bit_length() + e1
    t2 = m2.bit_length() + e2
    if t2 > t1:
        m1, e1, t1, m2, e2, t2 = m2, e2, t2, m1, e1, t1
    e_low = max(min(e1, e2), t1 - (P + 8))
    a1 = (m1 << (e1 - e_low)) if e1 >= e_low else (0 if (e_low - e1) >= m1.bit_length() else (m1 >> (e_low - e1)))
    a2 = (m2 << (e2 - e_low)) if e2 >= e_low else (0 if (e_low - e2) >= m2.bit_length() else (m2 >> (e_low - e2)))
    return dy_norm_dn(a1 + a2, e_low, P)


def dy_add_up(a, b, P: int = DY_P):
    m1, e1 = a
    m2, e2 = b
    if m1 == 0:
        return dy_norm_up(m2, e2, P)
    if m2 == 0:
        return dy_norm_up(m1, e1, P)
    t1 = m1.bit_length() + e1
    t2 = m2.bit_length() + e2
    if t2 > t1:
        m1, e1, t1, m2, e2, t2 = m2, e2, t2, m1, e1, t1
    e_low = max(min(e1, e2), t1 - (P + 8))
    if e1 >= e_low:
        a1 = m1 << (e1 - e_low)
    else:
        s1 = e_low - e1
        a1 = 1 if s1 >= m1.bit_length() else ((m1 + ((1 << s1) - 1)) >> s1)
    if e2 >= e_low:
        a2 = m2 << (e2 - e_low)
    else:
        s2 = e_low - e2
        a2 = 1 if s2 >= m2.bit_length() else ((m2 + ((1 << s2) - 1)) >> s2)
    return dy_norm_up(a1 + a2, e_low, P)


def dy_sub_dn(a, b, P: int = DY_P):
    if dy_cmp(a, b) <= 0:
        return DY_ZERO
    m1, e1 = a
    m2, e2 = b
    if m2 == 0:
        return dy_norm_dn(m1, e1, P)
    t1 = m1.bit_length() + e1
    e_low = max(min(e1, e2), t1 - (P + 32))
    a1 = (m1 << (e1 - e_low)) if e1 >= e_low else (0 if (e_low - e1) >= m1.bit_length() else (m1 >> (e_low - e1)))
    if e2 >= e_low:
        a2 = m2 << (e2 - e_low)
    else:
        s2 = e_low - e2
        a2 = 1 if s2 >= m2.bit_length() else ((m2 + ((1 << s2) - 1)) >> s2)
    if a1 <= a2:
        return DY_ZERO
    return dy_norm_dn(a1 - a2, e_low, P)


def dy_sub_up(a, b, P: int = DY_P):
    if dy_cmp(a, b) <= 0:
        return DY_ZERO
    m1, e1 = a
    m2, e2 = b
    if m2 == 0:
        return dy_norm_up(m1, e1, P)
    t1 = m1.bit_length() + e1
    e_low = max(min(e1, e2), t1 - (P + 32))
    if e1 >= e_low:
        a1 = m1 << (e1 - e_low)
    else:
        s1 = e_low - e1
        a1 = 1 if s1 >= m1.bit_length() else ((m1 + ((1 << s1) - 1)) >> s1)
    a2 = (m2 << (e2 - e_low)) if e2 >= e_low else (0 if (e_low - e2) >= m2.bit_length() else (m2 >> (e_low - e2)))
    if a1 <= a2:
        return DY_ZERO
    return dy_norm_up(a1 - a2, e_low, P)


def dy_pow_dn(base_lo, exp: int, P: int = DY_P):
    if exp < 0:
        raise CertRejectError(f"Negative exponent {exp} in dy_pow_dn")
    res = DY_ONE
    b = base_lo
    e = exp
    while e > 0:
        if e & 1:
            res = dy_mul_dn(res, b, P)
        e >>= 1
        if e > 0:
            b = dy_mul_dn(b, b, P)
    return res


def dy_pow_up(base_hi, exp: int, P: int = DY_P):
    if exp < 0:
        raise CertRejectError(f"Negative exponent {exp} in dy_pow_up")
    res = DY_ONE
    b = base_hi
    e = exp
    while e > 0:
        if e & 1:
            res = dy_mul_up(res, b, P)
        e >>= 1
        if e > 0:
            b = dy_mul_up(b, b, P)
    return res


def dy_neg_ln_iv(y_iv, N_terms: int = 180, P: int = DY_P):
    """Exact enclosure of -ln(y) for y in (0, 1] using -ln(y) = 2 * sum_{m>=0} z^{2m+1}/(2m+1), z=(1-y)/(1+y)."""
    yl, yh = y_iv
    if not dy_gt(yl, DY_ZERO) or dy_cmp(yh, DY_ONE) > 0 or dy_cmp(yl, yh) > 0:
        raise CertRejectError("dy_neg_ln_iv domain violation: require 0 < yl <= yh <= 1")
    if dy_cmp(yl, DY_ONE) == 0 and dy_cmp(yh, DY_ONE) == 0:
        return (DY_ZERO, DY_ZERO)
    z_lo = dy_div_dn(dy_sub_dn(DY_ONE, yh, P), dy_add_up(DY_ONE, yh, P), P)
    z_hi = dy_div_up(dy_sub_up(DY_ONE, yl, P), dy_add_dn(DY_ONE, yl, P), P)
    z2_lo = dy_mul_dn(z_lo, z_lo, P)
    z2_hi = dy_mul_up(z_hi, z_hi, P)
    if not dy_gt(DY_ONE, z2_hi):
        raise CertRejectError("dy_neg_ln_iv requires z^2 < 1")
    p_lo, p_hi = z_lo, z_hi
    s_lo, s_hi = DY_ZERO, DY_ZERO
    for m in range(N_terms):
        den = (2 * m + 1, 0)
        s_lo = dy_add_dn(s_lo, dy_div_dn(p_lo, den, P), P)
        s_hi = dy_add_up(s_hi, dy_div_up(p_hi, den, P), P)
        p_lo = dy_mul_dn(p_lo, z2_lo, P)
        p_hi = dy_mul_up(p_hi, z2_hi, P)
    tail_den_lo = dy_mul_dn((2 * N_terms + 1, 0), dy_sub_dn(DY_ONE, z2_hi, P), P)
    if not dy_gt(tail_den_lo, DY_ZERO):
        raise CertRejectError("dy_neg_ln_iv tail denominator non-positive")
    tail_hi = dy_div_up(p_hi, tail_den_lo, P)
    s_hi = dy_add_up(s_hi, tail_hi, P)
    return (dy_mul_dn(DY_TWO, s_lo, P), dy_mul_up(DY_TWO, s_hi, P))


def phi_dy_enclosure(x_iv, q_iv, N_factors: int, P: int = DY_P):
    """Exact enclosure of phi_q(x) = prod_{m>=0} (1 - x q^m)/(1 + x q^m) for x, q in (0, 1)."""
    xl, xh = x_iv
    ql, qh = q_iv
    if not (dy_gt(xl, DY_ZERO) and dy_gt(DY_ONE, xh) and dy_gt(ql, DY_ZERO) and dy_gt(DY_ONE, qh)):
        raise CertRejectError("phi_dy_enclosure requires x, q strictly in (0, 1)")
    lo = DY_ONE
    hi = DY_ONE
    xq_lo, xq_hi = xl, xh
    for _ in range(N_factors):
        if not dy_gt(DY_ONE, xq_hi):
            raise CertRejectError("phi_dy_enclosure factor x*q^m >= 1")
        num_lo = dy_sub_dn(DY_ONE, xq_hi, P)
        num_hi = dy_sub_up(DY_ONE, xq_lo, P)
        den_lo = dy_add_dn(DY_ONE, xq_lo, P)
        den_hi = dy_add_up(DY_ONE, xq_hi, P)
        lo = dy_mul_dn(lo, dy_div_dn(num_lo, den_hi, P), P)
        hi = dy_mul_up(hi, dy_div_up(num_hi, den_lo, P), P)
        xq_lo = dy_mul_dn(xq_lo, ql, P)
        xq_hi = dy_mul_up(xq_hi, qh, P)
    # Tail: prod_{m>=N} (1-x q^m)/(1+x q^m) >= prod_{m>=N} (1 - 2 x q^m) >= 1 - 2 x q^N / (1-q)
    # >= 1 - 2 x q^N / ((1 - x q^N)(1 - q)) since 0 < 1 - x q^N < 1 (when xq_hi < 1/2).
    if not dy_gt(DY_ONE, dy_mul_up(DY_TWO, xq_hi, P)):
        raise CertRejectError("phi_dy_enclosure tail requires 2 * x * q^N < 1")
    den_tail_lo = dy_mul_dn(dy_sub_dn(DY_ONE, xq_hi, P), dy_sub_dn(DY_ONE, qh, P), P)
    eps_hi = dy_div_up(dy_mul_up(DY_TWO, xq_hi, P), den_tail_lo, P)
    if not dy_gt(DY_ONE, eps_hi):
        raise CertRejectError("phi_dy_enclosure tail epsilon >= 1")
    lo_final = dy_mul_dn(lo, dy_sub_dn(DY_ONE, eps_hi, P), P)
    if not dy_gt(lo_final, DY_ZERO):
        raise CertRejectError("phi_dy_enclosure lower bound <= 0")
    return (lo_final, hi)


def fmt_rat_dp(f: Fraction, dp: int = 10) -> str:
    scale = 10 ** dp
    scaled = (f.numerator * scale) // f.denominator
    whole = scaled // scale
    rem = scaled % scale
    return f"{whole}.{rem:0{dp}d}"


def verify_cert(cert: dict) -> dict:
    if not isinstance(cert, dict):
        raise CertRejectError("Root JSON must be an object")
    if cert.get("schema_version") != "hunter_eta_c68a_lb_v1":
        raise CertRejectError(f"Invalid schema_version: {cert.get('schema_version')!r}")
    if cert.get("constant_id") != "C_68a" or cert.get("side") != "lower_bound":
        raise CertRejectError("Invalid constant_id or side")

    claimed_c = parse_exact_rat(cert.get("claimed_lower_bound"), "claimed_lower_bound")
    params = cert.get("parameters")
    if not isinstance(params, dict):
        raise CertRejectError("parameters must be an object")

    c_frac = parse_exact_rat(params.get("c"), "parameters.c")
    if c_frac != claimed_c:
        raise CertRejectError("claimed_lower_bound does not match parameters.c")
    if not (Fraction(0) < c_frac < Fraction(1)):
        raise CertRejectError("c must satisfy 0 < c < 1")
    if not (c_frac > LIVE_SOTA_C68A_LB):
        raise CertRejectError(f"c={c_frac} does not strictly beat live SOTA {LIVE_SOTA_C68A_LB}")

    q_frac = c_frac * c_frac
    R_frac = parse_exact_rat(params.get("R"), "parameters.R")
    r1_frac = parse_exact_rat(params.get("r1_tail_B"), "parameters.r1_tail_B")
    r2_frac = parse_exact_rat(params.get("r2_tail_B"), "parameters.r2_tail_B")
    if not (q_frac < R_frac < r1_frac < r2_frac < Fraction(1)):
        raise CertRejectError("Must satisfy q = c^2 < R < r1_tail_B < r2_tail_B < 1")

    N_phi = parse_exact_int(params.get("N_phi_factors"), "parameters.N_phi_factors", 1, 10000)
    k_cut = parse_exact_int(params.get("k_cut_exact"), "parameters.k_cut_exact", 1, 10000000)
    k_A = parse_exact_int(params.get("k_A_tail"), "parameters.k_A_tail", k_cut + 1, 1000000000000)
    k_B = parse_exact_int(params.get("k_B_tail"), "parameters.k_B_tail", k_cut + 1, 1000000000000)

    rad_raw = cert.get("radial_atoms")
    ker_raw = cert.get("kernel_atoms")
    if not isinstance(rad_raw, list) or len(rad_raw) == 0:
        raise CertRejectError("radial_atoms must be a non-empty list")
    if not isinstance(ker_raw, list) or len(ker_raw) == 0:
        raise CertRejectError("kernel_atoms must be a non-empty list")

    rad_atoms = []
    w_R_total = Fraction(0)
    for i, item in enumerate(rad_raw):
        if not isinstance(item, dict):
            raise CertRejectError(f"radial_atoms[{i}] must be object")
        tf = parse_exact_rat(item.get("t"), f"radial_atoms[{i}].t")
        wf = parse_exact_rat(item.get("w"), f"radial_atoms[{i}].w")
        if not (q_frac <= tf <= R_frac):
            raise CertRejectError(f"radial_atoms[{i}].t out of [q, R]")
        if wf <= 0:
            raise CertRejectError(f"radial_atoms[{i}].w must be strictly positive")
        if tf == R_frac:
            w_R_total += wf
        rad_atoms.append((tf, wf))
    if w_R_total <= 0:
        raise CertRejectError("Must include at least one positive radial atom at t == R")

    ker_atoms = []
    for j, item in enumerate(ker_raw):
        if not isinstance(item, dict):
            raise CertRejectError(f"kernel_atoms[{j}] must be object")
        sf = parse_exact_rat(item.get("s"), f"kernel_atoms[{j}].s")
        vf = parse_exact_rat(item.get("v"), f"kernel_atoms[{j}].v")
        if sf <= 0 or vf <= 0:
            raise CertRejectError(f"kernel_atoms[{j}] requires s > 0 and v > 0")
        ker_atoms.append((sf, vf))

    def parse_blocks(raw, name: str, start_k: int, end_k: int):
        if not isinstance(raw, list) or len(raw) == 0:
            raise CertRejectError(f"{name} must be a non-empty list")
        out = []
        expected = start_k
        for idx, pair in enumerate(raw):
            if not isinstance(pair, list) or len(pair) != 2:
                raise CertRejectError(f"{name}[{idx}] must be [L, U]")
            L = parse_exact_int(pair[0], f"{name}[{idx}][0]", start_k, end_k)
            U = parse_exact_int(pair[1], f"{name}[{idx}][1]", L, end_k)
            if L != expected:
                raise CertRejectError(f"{name}[{idx}] gap/overlap: expected L={expected}, got {L}")
            out.append((L, U))
            expected = U + 1
        if expected != end_k + 1:
            raise CertRejectError(f"{name} does not reach end_k={end_k} (stopped at {expected - 1})")
        return out

    blocks_A = parse_blocks(cert.get("blocks_A"), "blocks_A", k_cut, k_A - 1)
    blocks_B = parse_blocks(cert.get("blocks_B"), "blocks_B", k_cut, k_B - 1)

    # Exact Dyadic enclosures of all fundamental constants
    c_iv = dy_from_frac(c_frac)
    q_iv = dy_from_frac(q_frac)
    R_iv = dy_from_frac(R_frac)
    omR_iv = dy_from_frac(Fraction(1) - R_frac)
    invR_iv = dy_from_frac(Fraction(1) / R_frac)

    phi_c = phi_dy_enclosure(c_iv, q_iv, N_phi)
    kappa_iv = (dy_mul_dn(phi_c[0], phi_c[0]), dy_mul_up(phi_c[1], phi_c[1]))

    rad_iv = [(dy_from_frac(tf), dy_from_frac(wf)) for tf, wf in rad_atoms]
    ker_iv = [(dy_from_frac(sf), dy_from_frac(vf), dy_from_frac(vf * (Fraction(1) + sf))) for sf, vf in ker_atoms]

    # Exact upper bounds beta_c(t_i) <= beta_hi[i] <= 1 and wb_hi[i] = w_i_hi * beta_hi[i]
    wb_hi = []
    for (tf, _), (_, w_iv) in zip(rad_atoms, rad_iv):
        if tf == q_frac:
            b_hi = DY_ONE
        else:
            p1 = phi_dy_enclosure(dy_from_frac(q_frac * tf), q_iv, N_phi)
            p2 = phi_dy_enclosure(dy_from_frac(q_frac / tf), q_iv, N_phi)
            rat_iv = dy_from_frac((Fraction(1) - tf) / (Fraction(1) + tf))
            sig_lo = dy_mul_dn(dy_mul_dn(kappa_iv[0], rat_iv[0]), dy_mul_dn(p1[0], p2[0]))
            sig_hi = dy_mul_up(dy_mul_up(kappa_iv[1], rat_iv[1]), dy_mul_up(p1[1], p2[1]))
            if not dy_gt(DY_ONE, sig_hi):
                raise CertRejectError("sigma(t) >= 1 encountered")
            b_hi = dy_div_up(dy_sub_up(DY_ONE, sig_lo), dy_add_dn(DY_ONE, sig_lo))
            if dy_cmp(b_hi, DY_ONE) > 0:
                b_hi = DY_ONE
        wb_hi.append(dy_mul_up(w_iv[1], b_hi))

    # Exact lower bound G_R := gR_lo <= g_R (used as the fixed constant inside g_B)
    pR1 = phi_dy_enclosure(dy_from_frac(q_frac * R_frac), q_iv, N_phi)
    pR2 = phi_dy_enclosure(dy_from_frac(q_frac / R_frac), q_iv, N_phi)
    kR_lo = dy_mul_dn(dy_mul_dn(dy_div_dn(kappa_iv[0], DY_TWO), pR1[0]), pR2[0])
    gR_lo = dy_div_dn(dy_mul_dn(DY_TWO, kR_lo), dy_add_up(DY_ONE, dy_mul_up(kR_lo, omR_iv[1])))
    if not dy_gt(gR_lo, DY_ZERO):
        raise CertRejectError("gR_lo <= 0")

    # Exact upper bound C_nu_hi >= sum_j v_j * (1 + s_j) / s_j
    C_nu_hi = DY_ZERO
    for sf, vf in ker_atoms:
        term_hi = dy_from_frac(vf * (Fraction(1) + sf) / sf)[1]
        C_nu_hi = dy_add_up(C_nu_hi, term_hi)

    # ==========================================================================
    # STAGE 4 & 5: Exact Tail A (k >= k_A) and Exact Tail B (k >= k_B)
    # (Verified up-front in O(n_rad) exact integer/dyadic ops!)
    # ==========================================================================
    if not (w_R_total * (k_A + 1) > R_frac):
        raise CertRejectError("Stage 4 Tail A failed: w_R * (k_A + 1) <= R")

    c_tail_lo = dy_mul_dn(gR_lo, dy_from_frac((Fraction(1) - r2_frac) * (r2_frac - r1_frac))[0])
    q_r1_hi = dy_from_frac(q_frac / r1_frac)[1]
    if not dy_gt(DY_ONE, q_r1_hi):
        raise CertRejectError("Stage 5 Tail B requires q / r1 < 1")
    rhs_B_hi = dy_mul_up(C_nu_hi, dy_pow_up(q_r1_hi, k_B))
    for (tf, _), (_, w_iv) in zip(rad_atoms, rad_iv):
        t_r1_hi = dy_from_frac(tf / r1_frac)[1]
        if not dy_gt(DY_ONE, t_r1_hi):
            raise CertRejectError("Stage 5 Tail B requires t_i / r1 < 1")
        rhs_B_hi = dy_add_up(rhs_B_hi, dy_mul_up(w_iv[1], dy_pow_up(t_r1_hi, k_B)))
    if not dy_gt(c_tail_lo, rhs_B_hi):
        raise CertRejectError("Stage 5 Tail B failed: c_tail_lo <= rhs_B_hi")

    # ==========================================================================
    # STAGE 1: Exact low degrees 0 <= k < k_cut (Conditions A and B)
    # ==========================================================================
    n_rad = len(rad_atoms)
    t_pow_lo = [DY_ONE] * n_rad
    t_pow_hi = [DY_ONE] * n_rad
    R_kp1_lo, R_kp1_hi = R_iv
    q_k_lo, q_k_hi = DY_ONE, DY_ONE
    for k in range(k_cut):
        kp1 = (k + 1, 0)
        kp1kp2 = ((k + 1) * (k + 2), 0)
        tau_lo = dy_div_dn(R_kp1_lo, kp1)
        tau_hi = dy_div_up(R_kp1_hi, kp1)

        sA_lo = DY_ZERO
        sB_hi = DY_ZERO
        for idx in range(n_rad):
            sA_lo = dy_add_dn(sA_lo, dy_mul_dn(rad_iv[idx][1][0], t_pow_lo[idx]))
            sB_hi = dy_add_up(sB_hi, dy_mul_up(wb_hi[idx], t_pow_hi[idx]))

        nu_lo = DY_ZERO
        nu_hi = DY_ZERO
        for s_iv, _, v1s_iv in ker_iv:
            nu_lo = dy_add_dn(nu_lo, dy_div_dn(dy_mul_dn(v1s_iv[0], q_k_lo), dy_add_up(q_k_hi, s_iv[1])))
            nu_hi = dy_add_up(nu_hi, dy_div_up(dy_mul_up(v1s_iv[1], q_k_hi), dy_add_dn(q_k_lo, s_iv[0])))

        if not dy_gt(dy_add_dn(sA_lo, nu_lo), tau_hi):
            raise CertRejectError(f"Stage 1 Condition A failed at degree k={k}")

        term_J_hi = dy_mul_up(R_kp1_hi, dy_add_up(DY_ONE, dy_mul_up(kp1, omR_iv[1])))
        num_J_lo = dy_sub_dn(DY_ONE, term_J_hi)
        J_lo = dy_div_dn(dy_mul_dn(gR_lo, num_J_lo), kp1kp2) if num_J_lo[0] > 0 else DY_ZERO
        if not dy_gt(dy_add_dn(tau_lo, J_lo), dy_add_up(sB_hi, nu_hi)):
            raise CertRejectError(f"Stage 1 Condition B failed at degree k={k}")

        for idx in range(n_rad):
            t_pow_lo[idx] = dy_mul_dn(t_pow_lo[idx], rad_iv[idx][0][0])
            t_pow_hi[idx] = dy_mul_up(t_pow_hi[idx], rad_iv[idx][0][1])
        R_kp1_lo = dy_mul_dn(R_kp1_lo, R_iv[0])
        R_kp1_hi = dy_mul_up(R_kp1_hi, R_iv[1])
        q_k_lo = dy_mul_dn(q_k_lo, q_iv[0])
        q_k_hi = dy_mul_up(q_k_hi, q_iv[1])

    # ==========================================================================
    # STAGE 2 & 3: Rolle / Linear-Chord C^2 Block Checks on [k_cut, k_A-1] & [k_cut, k_B-1]
    # ==========================================================================
    gamma_hi = dy_neg_ln_iv(R_iv, 180)[1]
    sq_iv = dy_from_frac(q_frac / R_frac)
    alpha_q_iv = dy_neg_ln_iv(sq_iv, 180)
    s_iv_list = [dy_from_frac(tf / R_frac) for tf, _ in rad_atoms]
    is_at_R = [tf == R_frac for tf, _ in rad_atoms]
    alpha_iv_list = [(DY_ZERO, DY_ZERO) if is_at_R[i] else dy_neg_ln_iv(s_iv_list[i], 180) for i in range(n_rad)]
    EIGHT = (8, 0)

    def gA_lo_at(x: int):
        s_lo = DY_ZERO
        for idx in range(n_rad):
            p_lo = DY_ONE if is_at_R[idx] else dy_pow_dn(s_iv_list[idx][0], x)
            s_lo = dy_add_dn(s_lo, dy_mul_dn(rad_iv[idx][1][0], p_lo))
        val_lo = dy_mul_dn((x + 1, 0), s_lo)
        if not dy_gt(val_lo, R_iv[1]):
            return None
        return dy_sub_dn(val_lo, R_iv[1])

    for b_idx, (L, U) in enumerate(blocks_A):
        gL = gA_lo_at(L)
        if gL is None:
            raise CertRejectError(f"Stage 2 blocks_A[{b_idx}]=[{L},{U}] failed gA(L) > 0")
        if L == U:
            continue
        gU = gA_lo_at(U)
        if gU is None:
            raise CertRejectError(f"Stage 2 blocks_A[{b_idx}]=[{L},{U}] failed gA(U) > 0")
        g_min = gL if dy_cmp(gL, gU) <= 0 else gU
        M2 = DY_ZERO
        Up1 = (U + 1, 0)
        for idx in range(n_rad):
            if is_at_R[idx]:
                continue
            a_hi = alpha_iv_list[idx][1]
            ua = dy_mul_up(Up1, a_hi)
            if dy_gt(ua, DY_TWO):
                diff_hi = dy_sub_up(ua, DY_TWO)
                term = dy_mul_up(dy_mul_up(rad_iv[idx][1][1], dy_pow_up(s_iv_list[idx][1], L)), dy_mul_up(a_hi, diff_hi))
                M2 = dy_add_up(M2, term)
        d = U - L
        err_hi = dy_div_up(dy_mul_up((d * d, 0), M2), EIGHT)
        if not dy_gt(g_min, err_hi):
            raise CertRejectError(f"Stage 2 blocks_A[{b_idx}]=[{L},{U}] failed Rolle C^2 margin")

    def gB_lo_at(x: int):
        invR_x_lo = dy_pow_dn(invR_iv[0], x)
        sub_x_hi = dy_mul_up(R_iv[1], dy_add_up(DY_ONE, dy_mul_up((x + 1, 0), omR_iv[1])))
        if dy_gt(invR_x_lo, sub_x_hi):
            j_term_lo = dy_div_dn(dy_mul_dn(gR_lo, dy_sub_dn(invR_x_lo, sub_x_hi)), (x + 2, 0))
        else:
            j_term_lo = DY_ZERO
        pos_lo = dy_add_dn(R_iv[0], j_term_lo)
        s_hi = dy_mul_up(C_nu_hi, dy_pow_up(sq_iv[1], x))
        for idx in range(n_rad):
            p_hi = DY_ONE if is_at_R[idx] else dy_pow_up(s_iv_list[idx][1], x)
            s_hi = dy_add_up(s_hi, dy_mul_up(wb_hi[idx], p_hi))
        neg_hi = dy_mul_up((x + 1, 0), s_hi)
        if not dy_gt(pos_lo, neg_hi):
            return None
        return dy_sub_dn(pos_lo, neg_hi)

    for b_idx, (L, U) in enumerate(blocks_B):
        gL = gB_lo_at(L)
        if gL is None:
            raise CertRejectError(f"Stage 3 blocks_B[{b_idx}]=[{L},{U}] failed gB(L) > 0")
        if L == U:
            continue
        gU = gB_lo_at(U)
        if gU is None:
            raise CertRejectError(f"Stage 3 blocks_B[{b_idx}]=[{L},{U}] failed gB(U) > 0")
        g_min = gL if dy_cmp(gL, gU) <= 0 else gU
        Lp1 = (L + 1, 0)
        Up1 = (U + 1, 0)
        invR_U_hi = dy_pow_up(invR_iv[1], U)
        sub_U_lo = dy_mul_dn(R_iv[0], dy_add_dn(DY_ONE, dy_mul_dn(Up1, omR_iv[0])))
        Jtilde_U_hi = dy_div_up(dy_mul_up(gR_lo, dy_sub_up(invR_U_hi, sub_U_lo)), ((U + 1) * (U + 2), 0))
        M2 = dy_mul_up(dy_mul_up(gamma_hi, dy_add_up(DY_TWO, dy_mul_up(Up1, gamma_hi))), Jtilde_U_hi)
        for idx in range(n_rad):
            if is_at_R[idx]:
                continue
            a_lo, a_hi = alpha_iv_list[idx]
            la = dy_mul_dn(Lp1, a_lo)
            if dy_gt(DY_TWO, la):
                diff_hi = dy_sub_up(DY_TWO, la)
                term = dy_mul_up(dy_mul_up(wb_hi[idx], dy_pow_up(s_iv_list[idx][1], L)), dy_mul_up(a_hi, diff_hi))
                M2 = dy_add_up(M2, term)
        la_q = dy_mul_dn(Lp1, alpha_q_iv[0])
        if dy_gt(DY_TWO, la_q):
            diff_q_hi = dy_sub_up(DY_TWO, la_q)
            term_q = dy_mul_up(dy_mul_up(C_nu_hi, dy_pow_up(sq_iv[1], L)), dy_mul_up(alpha_q_iv[1], diff_q_hi))
            M2 = dy_add_up(M2, term_q)
        d = U - L
        err_hi = dy_div_up(dy_mul_up((d * d, 0), M2), EIGHT)
        if not dy_gt(g_min, err_hi):
            raise CertRejectError(f"Stage 3 blocks_B[{b_idx}]=[{L},{U}] failed Rolle C^2 margin")

    return {
        "status": "CERTIFIED_PASS",
        "certified_c_exact": f"{c_frac.numerator}/{c_frac.denominator}",
        "certified_c_10dp": fmt_rat_dp(c_frac, 10),
        "live_sota_beaten": f"{LIVE_SOTA_C68A_LB.numerator}/{LIVE_SOTA_C68A_LB.denominator}",
        "n_radial_atoms": n_rad,
        "n_kernel_atoms": len(ker_atoms),
        "k_cut": k_cut,
        "k_A": k_A,
        "k_B": k_B,
        "n_blocks_A": len(blocks_A),
        "n_blocks_B": len(blocks_B),
    }


def run_negative_controls(valid_cert: dict) -> int:
    tests = []

    # NC01: duplicate key at root
    tests.append(("NC01_dup_key_root", lambda: verify_cert(load_strict_json('{"a": 1, "a": 2}'))))
    # NC02: duplicate key nested
    tests.append(("NC02_dup_key_nested", lambda: verify_cert(load_strict_json('{"parameters": {"c": "1/2", "c": "1/2"}}'))))
    # NC03: decimal float in JSON
    tests.append(("NC03_float_json", lambda: verify_cert(load_strict_json('{"x": 0.5275503}'))))
    # NC04: scientific float in JSON
    tests.append(("NC04_sci_float_json", lambda: verify_cert(load_strict_json('{"x": 1E-5}'))))
    # NC05: NaN in JSON
    tests.append(("NC05_nan_json", lambda: verify_cert(load_strict_json('{"x": NaN}'))))

    # NC06: Int64 overflow (2^63)
    def nc06():
        c = copy.deepcopy(valid_cert)
        c["parameters"]["k_A_tail"] = 1 << 63
        verify_cert(c)
    tests.append(("NC06_int64_overflow", nc06))

    # NC07: forged claimed_lower_bound mismatch
    def nc07():
        c = copy.deepcopy(valid_cert)
        c["claimed_lower_bound"] = "5275504/10000000"
        verify_cert(c)
    tests.append(("NC07_claimed_c_mismatch", nc07))

    # NC08: forged higher c = 5276000/10000000 with updated q atom (reaches Stage 1 and fails!)
    def nc08():
        c = copy.deepcopy(valid_cert)
        c_hi = Fraction(5276000, 10000000)
        q_hi = c_hi * c_hi
        c["claimed_lower_bound"] = f"{c_hi.numerator}/{c_hi.denominator}"
        c["parameters"]["c"] = f"{c_hi.numerator}/{c_hi.denominator}"
        c["radial_atoms"][0]["t"] = f"{q_hi.numerator}/{q_hi.denominator}"
        verify_cert(c)
    tests.append(("NC08_forged_higher_c", nc08))

    # NC09: negative radial weight
    def nc09():
        c = copy.deepcopy(valid_cert)
        c["radial_atoms"][0]["w"] = "-1/1000"
        verify_cert(c)
    tests.append(("NC09_negative_weight", nc09))

    # NC10: gap in blocks_A
    def nc10():
        c = copy.deepcopy(valid_cert)
        del c["blocks_A"][10]
        verify_cert(c)
    tests.append(("NC10_gap_blocks_A", nc10))

    # NC11: truncated blocks_B coverage
    def nc11():
        c = copy.deepcopy(valid_cert)
        c["blocks_B"][-1][1] -= 1
        verify_cert(c)
    tests.append(("NC11_gap_blocks_B", nc11))

    # NC12: overwide merged block in blocks_A (tests Rolle M2_A rejection!)
    def nc12():
        c = copy.deepcopy(valid_cert)
        L0 = c["blocks_A"][0][0]
        U1 = c["blocks_A"][200][1]
        c["blocks_A"] = [[L0, U1]] + c["blocks_A"][201:]
        verify_cert(c)
    tests.append(("NC12_overwide_rolle_A", nc12))

    # NC13: Tail A too small (shrink k_A_tail to k_cut + 100 and truncate blocks_A to match)
    def nc13():
        c = copy.deepcopy(valid_cert)
        new_end = c["blocks_A"][5][1]
        c["blocks_A"] = c["blocks_A"][:6]
        c["parameters"]["k_A_tail"] = new_end + 1
        verify_cert(c)
    tests.append(("NC13_tail_A_too_small", nc13))

    # NC14: Tail B too small (shrink k_B_tail and truncate blocks_B to match)
    def nc14():
        c = copy.deepcopy(valid_cert)
        new_end = c["blocks_B"][5][1]
        c["blocks_B"] = c["blocks_B"][:6]
        c["parameters"]["k_B_tail"] = new_end + 1
        verify_cert(c)
    tests.append(("NC14_tail_B_too_small", nc14))

    passed = 0
    for name, fn in tests:
        rejected = False
        try:
            fn()
        except CertRejectError:
            rejected = True
        if not rejected:
            raise CertRejectError(f"Negative control {name} FAILED to reject!")
        passed += 1
    return passed


def main():
    t0_ns = time.perf_counter_ns()
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else (Path(__file__).resolve().parent / "c68a_lb_cert.json")
    run_ncs = "--no-nc" not in sys.argv
    raw = cert_path.read_text(encoding="utf-8")
    cert = load_strict_json(raw)
    res = verify_cert(cert)
    res["cert_verify_ms"] = (time.perf_counter_ns() - t0_ns) // 1000000
    if run_ncs:
        t1_ns = time.perf_counter_ns()
        n_nc = run_negative_controls(cert)
        res["negative_controls_rejected"] = f"{n_nc}/{n_nc}"
        res["nc_ms"] = (time.perf_counter_ns() - t1_ns) // 1000000
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    try:
        main()
    except CertRejectError as exc:
        print(f"REJECTED: {exc}", file=sys.stderr)
        sys.exit(1)
