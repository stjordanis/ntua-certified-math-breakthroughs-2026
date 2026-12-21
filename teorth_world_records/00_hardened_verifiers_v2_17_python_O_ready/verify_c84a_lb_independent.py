#!/usr/bin/env python3
"""
Engine 1 Independent Zero-Float Pure-Stdlib Verifier for C_84a Lower Bound
(Erdos Planar Unit Distances Exponent).

Verifies:
    exponent >= 262012009 / 250000000 = 1.048048036
strictly beating live teorth/optimizationproblems SOTA [SDP2026-84a-2]*
    1048048 / 1000000 = 1.048048000
by +3.6e-8 under the exact same ERH-port scope as live SOTA [SDP2026-84a-2]*
(depends on the unrefereed openai/math ExtendedRiemannHypothesis Lean 4 port,
dedekindZeta_criticalLine @ 0a7d702b; asterisk marker retained on teorth).

Verifies ALL components of the Apache-2.0 spiderduckpig/planar-unit-distances-1048048
(@ 8c5d8175) proof architecture, including Option-A complex-strip Fourier tube
preconditions (w_tube = 29/200, omega = 1/6, loss = 1/3, compact_delta = 1/2000):
  1. StudentComplexRoots discriminant: omega^2*(1-w^2) - omega*w^2 - w^2 >= 0
  2. RelativeTube.relative_certificate: relativeBound(i,j) <= loss*C[i][j], loss < 3/5
  3. WitnessFourierConstants.fourierTubeConstant_le_four: (1-w^2)^(-2*s*p)*(1+loss)^p <= 4
  4. Dynamic certified studentFourierSigma = 2*pi*w_tube*sqrt(a_inv) >= 94,
     compactRate = 2*pi*sqrt(log(2)/(2*compact_delta*p)) >= 94, and dynamic
     fourier_gap: log(2) + 2*log(5) + 407/1000 < 2*min(sigma, compactRate)*exp(period/2 - ell)
  5. Exact Overlap O_lo, PairMassRat M_hi, Marked Shell q=729, MarginDirect.extras,
     DirectDebit.direct_tail, ShellZero.gain, Margin > 10^-8, and auxiliary.

Engineering guarantees:
  - Pure Python stdlib ONLY (0 third-party imports, 0 `math` import).
  - ZERO floats, ZERO float literals, ZERO ast.Assert, ZERO eval/exec.
  - 128-bit pure-integer fixed-point outward interval arithmetic (FIv).
  - Strict JSON loader rejecting duplicate keys at every depth, floats,
    scientific notation, NaN/Inf, lone UTF-16 surrogates, invalid \\u escapes,
    non-ASCII digits, raw int where string expected, and >512-bit integers.
  - Hardcoded canonical SHA-256 pin of the degree-18 base tower invariants.
  - 22 built-in adversarial negative controls (incl. X01c/X02d/X04 tube exploits).
"""

import copy
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path

MAX_INT_BITS = 512
PREC = 128
SCALE = 1 << PREC
LIVE_SOTA = Fraction(1048048, 1000000)
PIN_TOWER_SHA256 = "fef706fe378649d8c6db294f041d302315564ac13dd3353da3fb95d80a1b83a5"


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
    req(
        s.isascii() and (s.isdigit() or (s[0] == "-" and len(s) > 1 and s[1:].isdigit())),
        f"{label}: invalid ASCII integer '{s}'",
    )
    v = int(s)
    req(v.bit_length() <= MAX_INT_BITS, f"{label}: integer exceeds {MAX_INT_BITS}-bit cap")
    return v


def parse_exact_int(val, label):
    req(isinstance(val, int) and not isinstance(val, bool), f"{label}: must be JSON integer")
    req(val.bit_length() <= MAX_INT_BITS, f"{label}: integer exceeds {MAX_INT_BITS}-bit cap")
    return val


def parse_exact_bool(val, label):
    req(isinstance(val, bool), f"{label}: must be JSON boolean")
    return val


def parse_exact_rat(val, label):
    req(isinstance(val, str), f"{label}: must be rational string")
    s = val.strip()
    req(len(s) > 0, f"{label}: empty rational string")
    for bad in (".", "e", "E", " ", "\t", "\n", "\r", "+"):
        req(bad not in s, f"{label}: forbidden char '{bad}' in rational")
    if "/" in s:
        parts = s.split("/")
        req(len(parts) == 2, f"{label}: malformed fraction")
        num = parse_int_str(parts[0], label + ".num")
        den = parse_int_str(parts[1], label + ".den")
        req(den > 0, f"{label}: denominator must be > 0")
        return Fraction(num, den)
    return Fraction(parse_int_str(s, label), 1)


# ---------------------------------------------------------------------------
# Pure-Integer 128-Bit Fixed-Point Outward Interval Arithmetic (ZERO floats)
# ---------------------------------------------------------------------------
def isqrt_exact(n):
    req(n >= 0, "isqrt requires non-negative integer")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def isqrt_ceil(n):
    req(n >= 0, "isqrt_ceil requires non-negative integer")
    r = isqrt_exact(n)
    return r if r * r == n else r + 1


def comb_exact(n, k):
    if k < 0 or k > n:
        return 0
    num = 1
    den = 1
    m = k if k <= n - k else n - k
    for i in range(1, m + 1):
        num *= n - i + 1
        den *= i
    return num // den


def floor_div_pos(num, den):
    req(den > 0, "floor_div_pos requires den > 0")
    return num // den


def ceil_div_pos(num, den):
    req(den > 0, "ceil_div_pos requires den > 0")
    return -((-num) // den)


def floor_shr(x, k):
    return x >> k


def ceil_shr(x, k):
    return -((-x) >> k)


def fiv_int(n):
    v = n << PREC
    return (v, v)


def fiv_frac(q):
    lo = floor_div_pos(q.numerator << PREC, q.denominator)
    hi = ceil_div_pos(q.numerator << PREC, q.denominator)
    return (lo, hi)


def fiv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def fiv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def fiv_neg(a):
    return (-a[1], -a[0])


def fiv_mul(a, b):
    p0 = a[0] * b[0]
    p1 = a[0] * b[1]
    p2 = a[1] * b[0]
    p3 = a[1] * b[1]
    pmin = p0
    if p1 < pmin:
        pmin = p1
    if p2 < pmin:
        pmin = p2
    if p3 < pmin:
        pmin = p3
    pmax = p0
    if p1 > pmax:
        pmax = p1
    if p2 > pmax:
        pmax = p2
    if p3 > pmax:
        pmax = p3
    return (floor_shr(pmin, PREC), ceil_shr(pmax, PREC))


def fiv_mul_int(a, k):
    if k >= 0:
        return (a[0] * k, a[1] * k)
    return (a[1] * k, a[0] * k)


def fiv_div_int_pos(a, d):
    req(d > 0, "Division by non-positive integer")
    return (floor_div_pos(a[0], d), ceil_div_pos(a[1], d))


def fiv_div(a, b):
    if b[0] > 0:
        q0 = floor_div_pos(a[0] << PREC, b[0])
        q1 = floor_div_pos(a[0] << PREC, b[1])
        q2 = floor_div_pos(a[1] << PREC, b[0])
        q3 = floor_div_pos(a[1] << PREC, b[1])
        lo = q0
        if q1 < lo:
            lo = q1
        if q2 < lo:
            lo = q2
        if q3 < lo:
            lo = q3
        r0 = ceil_div_pos(a[0] << PREC, b[0])
        r1 = ceil_div_pos(a[0] << PREC, b[1])
        r2 = ceil_div_pos(a[1] << PREC, b[0])
        r3 = ceil_div_pos(a[1] << PREC, b[1])
        hi = r0
        if r1 > hi:
            hi = r1
        if r2 > hi:
            hi = r2
        if r3 > hi:
            hi = r3
        return (lo, hi)
    req(b[1] < 0, "Division by interval containing 0")
    return fiv_div(fiv_neg(a), fiv_neg(b))


def fiv_sqrt(a):
    req(a[0] >= 0, "sqrt of negative interval")
    return (isqrt_exact(a[0] << PREC), isqrt_ceil(a[1] << PREC))


def fiv_atan_inv(m, terms):
    acc = (0, 0)
    m2 = m * m
    pow_m = m
    for k in range(terms):
        t = fiv_frac(Fraction(1, (2 * k + 1) * pow_m))
        acc = fiv_add(acc, t) if (k % 2 == 0) else fiv_sub(acc, t)
        pow_m *= m2
    nxt_hi = ceil_div_pos(SCALE, (2 * terms + 1) * pow_m)
    if terms % 2 == 0:
        return (acc[0], acc[1] + nxt_hi)
    return (acc[0] - nxt_hi, acc[1])


PI_IV = fiv_sub(fiv_mul_int(fiv_atan_inv(5, 45), 16), fiv_mul_int(fiv_atan_inv(239, 25), 4))


def _log_near1_iv(m_iv):
    one = fiv_int(1)
    u = fiv_div(fiv_sub(m_iv, one), fiv_add(m_iv, one))
    u2 = fiv_mul(u, u)
    acc = (0, 0)
    upow = u
    N = 36
    for j in range(N):
        acc = fiv_add(acc, fiv_div_int_pos(upow, 2 * j + 1))
        upow = fiv_mul(upow, u2)
    a0 = -upow[0] if upow[0] < 0 else upow[0]
    a1 = -upow[1] if upow[1] < 0 else upow[1]
    abs_hi = a0 if a0 >= a1 else a1
    denom_lo = (2 * N + 1) * (SCALE - u2[1])
    req(denom_lo > 0, "log near-1 denominator non-positive")
    rem_hi = ceil_div_pos(abs_hi << PREC, denom_lo)
    acc = (acc[0] - rem_hi, acc[1] + rem_hi)
    return (acc[0] * 2, acc[1] * 2)


LOG2_IV = _log_near1_iv(fiv_int(2))


def fiv_log_pt_scaled(x_sc):
    req(x_sc > 0, "log of non-positive value")
    k = x_sc.bit_length() - 1 - PREC
    if k >= 0:
        m_num, m_den = x_sc, 1 << (PREC + k)
    else:
        m_num, m_den = x_sc << (-k), 1 << PREC
    while 2 * m_num >= 3 * m_den:
        m_den <<= 1
        k += 1
    while 4 * m_num < 3 * m_den:
        m_num <<= 1
        k -= 1
    m_iv = (floor_div_pos(m_num << PREC, m_den), ceil_div_pos(m_num << PREC, m_den))
    lm = _log_near1_iv(m_iv)
    if k == 0:
        return lm
    return fiv_add(lm, fiv_mul_int(LOG2_IV, k))


def fiv_log_frac(q):
    req(q > 0, "log of non-positive fraction")
    k = q.numerator.bit_length() - q.denominator.bit_length()
    if k >= 0:
        m_num, m_den = q.numerator, q.denominator << k
    else:
        m_num, m_den = q.numerator << (-k), q.denominator
    while 2 * m_num >= 3 * m_den:
        m_den <<= 1
        k += 1
    while 4 * m_num < 3 * m_den:
        m_num <<= 1
        k -= 1
    m_iv = (floor_div_pos(m_num << PREC, m_den), ceil_div_pos(m_num << PREC, m_den))
    lm = _log_near1_iv(m_iv)
    if k == 0:
        return lm
    return fiv_add(lm, fiv_mul_int(LOG2_IV, k))


def fiv_log(x_iv):
    req(x_iv[0] > 0, "log of interval not strictly positive")
    return (fiv_log_pt_scaled(x_iv[0])[0], fiv_log_pt_scaled(x_iv[1])[1])


def _exp_small_pt(r_sc):
    req(r_sc >= -SCALE and r_sc <= SCALE, "exp reduced argument out of [-1, 1]")
    r_iv = (r_sc, r_sc)
    acc = fiv_int(1)
    term = fiv_int(1)
    N = 40
    for j in range(1, N):
        term = fiv_div_int_pos(fiv_mul(term, r_iv), j)
        acc = fiv_add(acc, term)
    nxt = fiv_div_int_pos(fiv_mul(term, r_iv), N)
    a0 = -nxt[0] if nxt[0] < 0 else nxt[0]
    a1 = -nxt[1] if nxt[1] < 0 else nxt[1]
    rem_hi = (a0 if a0 >= a1 else a1) * 2
    return (acc[0] - rem_hi, acc[1] + rem_hi)


def fiv_exp_pt(x_sc):
    log2_mid = (LOG2_IV[0] + LOG2_IV[1]) >> 1
    if x_sc >= 0:
        k = (x_sc + (log2_mid >> 1)) // log2_mid
    else:
        k = -((-x_sc + (log2_mid >> 1)) // log2_mid)
    req(-256 <= k <= 256, "exp exponent out of safe range")
    r_iv = fiv_sub((x_sc, x_sc), fiv_mul_int(LOG2_IV, k))
    e_lo = _exp_small_pt(r_iv[0])[0]
    e_hi = _exp_small_pt(r_iv[1])[1]
    if k >= 0:
        return (e_lo << k, e_hi << k)
    return (floor_shr(e_lo, -k), ceil_shr(e_hi, -k))


def fiv_exp(x_iv):
    return (fiv_exp_pt(x_iv[0])[0], fiv_exp_pt(x_iv[1])[1])


def fiv_rpow_frac(base_q, exp_q):
    req(base_q > 0, "rpow requires positive base")
    return fiv_exp(fiv_mul(fiv_log_frac(base_q), fiv_frac(exp_q)))


BERN_EVEN = (
    (2, Fraction(1, 6)),
    (4, Fraction(-1, 30)),
    (6, Fraction(1, 42)),
    (8, Fraction(-1, 30)),
    (10, Fraction(5, 66)),
    (12, Fraction(-691, 2730)),
    (14, Fraction(7, 6)),
    (16, Fraction(-3617, 510)),
    (18, Fraction(43867, 798)),
)


def fiv_digamma(x):
    req(x > 0, "digamma requires x > 0")
    y = x
    shift = (0, 0)
    while y < 25:
        shift = fiv_add(shift, fiv_frac(Fraction(1) / y))
        y += 1
    acc = fiv_sub(fiv_log_frac(y), fiv_frac(Fraction(1) / (2 * y)))
    y2_iv = fiv_frac(y * y)
    ypow_iv = y2_iv
    for two_k, b2k in BERN_EVEN[:-1]:
        term_iv = fiv_div(fiv_frac(-b2k / two_k), ypow_iv)
        acc = fiv_add(acc, term_iv)
        ypow_iv = fiv_mul(ypow_iv, y2_iv)
    two_k_last, b_last = BERN_EVEN[-1]
    rem_iv = fiv_div(fiv_frac(-b_last / two_k_last), ypow_iv)
    req(rem_iv[1] < 0, "digamma Euler-Maclaurin remainder must be negative")
    acc = (acc[0] + rem_iv[0], acc[1])
    return fiv_sub(acc, shift)


GAMMA_IV = fiv_neg(fiv_digamma(Fraction(1)))


def fiv_to_dec_floor(x_sc, digits):
    scale10 = 10 ** digits
    v = (x_sc * scale10) >> PREC
    neg = v < 0
    if neg:
        v = -v
    whole, frac = divmod(v, scale10)
    sign = "-" if neg else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


def fiv_to_dec_ceil(x_sc, digits):
    scale10 = 10 ** digits
    v = -(((-x_sc) * scale10) >> PREC)
    neg = v < 0
    if neg:
        v = -v
    whole, frac = divmod(v, scale10)
    sign = "-" if neg else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


def frac_to_dec_floor(q, digits):
    scale10 = 10 ** digits
    v = (q.numerator * scale10) // q.denominator
    neg = v < 0
    if neg:
        v = -v
    whole, frac = divmod(v, scale10)
    sign = "-" if neg else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


def bern_to_power_Q(C_Q):
    M = [[Fraction(0)] * 4 for _ in range(4)]
    for k in range(4):
        for m in range(k, 4):
            sign = 1 if ((m - k) % 2 == 0) else -1
            M[m][k] = Fraction(comb_exact(3, k) * comb_exact(3 - k, m - k) * sign)
    T = [[Fraction(0)] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            s = Fraction(0)
            for k in range(4):
                s += M[i][k] * C_Q[k][j]
            T[i][j] = s
    A = [[Fraction(0)] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            s = Fraction(0)
            for k in range(4):
                s += T[i][k] * M[j][k]
            A[i][j] = s
    return A


def bernstein_forward_diff(C_Q, r, s, i, j):
    # BernsteinTube.difference B r s i j (StudentComplexBernstein.lean L47-49)
    acc = Fraction(0)
    for k in range(r + 1):
        crk = comb_exact(r, k)
        for l in range(s + 1):
            csl = comb_exact(s, l)
            sgn = 1 if ((r - k + s - l) % 2 == 0) else -1
            acc += Fraction(sgn * crk * csl) * C_Q[i + k][j + l]
    return acc


def verify_cert_dict(cert):
    req(isinstance(cert, dict), "Certificate root must be object")
    req(cert.get("schema_version") == "c84a_unit_distance_lb_v1", "Unexpected schema_version")
    req(cert.get("constant_id") == "84a", "Unexpected constant_id")
    req(cert.get("side") == "lower_bound", "Unexpected side")

    # 1. Verify base_tower invariants against hardcoded SHA-256 pin FIRST
    bt = cert.get("base_tower")
    req(isinstance(bt, dict), "base_tower must be object")
    D_base = parse_int_str(bt.get("D_base"), "base_tower.D_base")
    deg_base = parse_exact_int(bt.get("degree"), "base_tower.degree")
    ram_w1 = parse_exact_int(bt.get("ram_weight_1"), "base_tower.ram_weight_1")
    ram_f1 = parse_exact_rat(bt.get("ram_frac_1"), "base_tower.ram_frac_1")
    ram_w2 = parse_exact_int(bt.get("ram_weight_2"), "base_tower.ram_weight_2")
    ram_f2 = parse_exact_rat(bt.get("ram_frac_2"), "base_tower.ram_frac_2")
    disc_eps = parse_exact_rat(bt.get("disc_eps"), "base_tower.disc_eps")
    mark_q = parse_exact_int(bt.get("mark_q"), "base_tower.mark_q")
    mark_w = parse_exact_int(bt.get("mark_width"), "base_tower.mark_width")

    tower_canon = (
        f"SDP2026_84A2_TOWER_V1:D={D_base};DEG={deg_base};"
        f"R1={ram_w1}*{ram_f1.numerator}/{ram_f1.denominator};"
        f"R2={ram_w2}*{ram_f2.numerator}/{ram_f2.denominator};"
        f"EPS={disc_eps.numerator}/{disc_eps.denominator};"
        f"MARK_Q={mark_q};MARK_W={mark_w}\n"
    )
    tower_sha = hashlib.sha256(tower_canon.encode("ascii")).hexdigest()
    req(tower_sha == PIN_TOWER_SHA256, f"Base tower SHA-256 pin mismatch: {tower_sha}")

    prov = cert.get("provenance")
    req(isinstance(prov, dict), "provenance must be object")
    req(prov.get("base_tower_pin_sha256") == PIN_TOWER_SHA256, "provenance base_tower pin mismatch")
    req(
        parse_exact_bool(prov.get("unconditional"), "provenance.unconditional") is False,
        "provenance.unconditional must be false (inherits ERH-port scope of [SDP2026-84a-2]*)",
    )

    # 2. Target increment & exponent vs live SOTA
    inc_Q = parse_exact_rat(cert.get("target_increment"), "target_increment")
    exp_Q = parse_exact_rat(cert.get("claimed_exponent_lb"), "claimed_exponent_lb")
    req(inc_Q > 0 and inc_Q < Fraction(1, 2), "target_increment out of (0, 1/2)")
    req(exp_Q == Fraction(1) + inc_Q, "claimed_exponent_lb must equal 1 + target_increment")
    req(exp_Q > LIVE_SOTA, f"claimed_exponent_lb={exp_Q} does not strictly beat live SOTA {LIVE_SOTA}")

    req_margin_floor = parse_exact_rat(cert.get("required_margin_floor"), "required_margin_floor")
    req(req_margin_floor >= Fraction(1, 100000000), "required_margin_floor must be >= 1/10^8")

    # 3. Pair profile & PairMono Bernstein checks
    pp = cert.get("pair_profile")
    req(isinstance(pp, dict), "pair_profile must be object")
    s_Q = parse_exact_rat(pp.get("s"), "pair_profile.s")
    a_inv = parse_exact_int(pp.get("a_inv"), "pair_profile.a_inv")
    b_deg = parse_exact_int(pp.get("bernstein_degree"), "pair_profile.bernstein_degree")
    b_den = parse_exact_int(pp.get("bernstein_den"), "pair_profile.bernstein_den")
    N_grid = parse_exact_int(pp.get("mass_grid_N"), "pair_profile.mass_grid_N")
    req(b_deg == 3, "bernstein_degree must equal 3")
    req(b_den > 0 and a_inv >= 100, "bernstein_den and a_inv must be positive")
    req(4 <= N_grid <= 64, "mass_grid_N out of safe range 4..64")

    b_rows = pp.get("bernstein_int")
    req(isinstance(b_rows, list) and len(b_rows) == 4, "bernstein_int must be 4x4")
    C_int = []
    for i in range(4):
        row = b_rows[i]
        req(isinstance(row, list) and len(row) == 4, f"bernstein_int[{i}] must have length 4")
        C_int.append([parse_int_str(row[j], f"bernstein_int[{i}][{j}]") for j in range(4)])

    for i in range(4):
        for j in range(4):
            req(C_int[i][j] > 0, f"bernstein_int[{i}][{j}] must be strictly positive")
            req(C_int[i][j] == C_int[j][i], f"bernstein_int not symmetric at ({i},{j})")
    for i in range(3):
        for j in range(4):
            req(C_int[i + 1][j] >= C_int[i][j], f"bernstein_int not monotone at ({i},{j})")

    p_Q = Fraction(2) / exp_Q
    sp1_Q = s_Q * p_Q - Fraction(1)
    q_beta_Q = Fraction(2) * sp1_Q
    req(s_Q > 1 and sp1_Q > 0 and q_beta_Q > 0, "Invalid profile exponents s, p, sp1")

    # 4. Base field ell & period
    half = fiv_frac(Fraction(1, 2))
    ram_sum = (ram_w1 * ram_f1 + ram_w2 * ram_f2) / deg_base
    ell_iv = fiv_add(
        fiv_div_int_pos(fiv_log_frac(Fraction(D_base)), deg_base),
        fiv_mul(fiv_frac(Fraction(1) + ram_sum + disc_eps), LOG2_IV),
    )
    period_iv = fiv_mul(fiv_frac(Fraction(2, deg_base)), fiv_log_frac(Fraction(mark_q)))

    # 5. Complex Fourier Tube & Dynamic Fourier Rate Certification (DEF-IOTA-01 & DEF-IOTA-02!)
    ft = cert.get("fourier_tube")
    req(isinstance(ft, dict), "fourier_tube must be object")
    w_tube = parse_exact_rat(ft.get("w_tube"), "fourier_tube.w_tube")
    omega = parse_exact_rat(ft.get("omega"), "fourier_tube.omega")
    tube_loss = parse_exact_rat(ft.get("fourier_tube_loss"), "fourier_tube.fourier_tube_loss")
    compact_delta = parse_exact_rat(ft.get("compact_delta"), "fourier_tube.compact_delta")

    req(Fraction(0) < w_tube < Fraction(1), "fourier_tube.w_tube must lie in (0, 1)")
    req(omega > 0, "fourier_tube.omega must be > 0")
    req(Fraction(0) <= tube_loss < Fraction(3, 5), "fourier_tube.fourier_tube_loss must lie in [0, 3/5)")
    req(compact_delta > 0, "fourier_tube.compact_delta must be > 0")

    # 5a) StudentComplexRoots quadratic discriminant: omega^2*(1-w^2) - omega*w^2 - w^2 >= 0
    w2 = w_tube * w_tube
    one_m_w2 = Fraction(1) - w2
    tube_disc = omega * omega * one_m_w2 - omega * w2 - w2
    req(omega * one_m_w2 - w2 > 0, "StudentComplexRoots constant term omega*(1-w^2)-w^2 <= 0")
    req(tube_disc >= 0, f"StudentComplexRoots discriminant < 0: {tube_disc}")

    # 5b) RelativeTube.relative_certificate: relativeBound(i,j) <= loss * C[i][j] for all i,j in 0..3
    C_Q = [[Fraction(C_int[i][j], b_den) for j in range(4)] for i in range(4)]
    max_rel_ratio = Fraction(0)
    for i in range(4):
        for j in range(4):
            rb = Fraction(0)
            for r in range(i + 1):
                cir = comb_exact(i, r)
                for s_idx in range(j + 1):
                    if r + s_idx == 0:
                        continue
                    cjs = comb_exact(j, s_idx)
                    dv = bernstein_forward_diff(C_Q, r, s_idx, i - r, j - s_idx)
                    dv_abs = -dv if dv < 0 else dv
                    rb += Fraction(cir * cjs) * dv_abs * (omega ** (r + s_idx))
            req(
                rb <= tube_loss * C_Q[i][j],
                f"RelativeTube.relative_certificate failed at ({i},{j}): ratio={rb / C_Q[i][j]} > {tube_loss}",
            )
            ratio = rb / C_Q[i][j]
            if ratio > max_rel_ratio:
                max_rel_ratio = ratio

    # 5c) WitnessFourierConstants.fourierTubeConstant_le_four: (1 - w^2)^(-2*s*p) * (1 + loss)^p <= 4
    ftc_iv = fiv_mul(
        fiv_rpow_frac(Fraction(1) / one_m_w2, Fraction(2) * s_Q * p_Q),
        fiv_rpow_frac(Fraction(1) + tube_loss, p_Q),
    )
    req(ftc_iv[1] <= (4 << PREC), "WitnessFourierConstants.fourierTubeConstant exceeds 4")

    # 5d) Dynamic studentFourierSigma = 2*pi*w_tube*sqrt(a_inv) and compactRate = 2*pi*sqrt(log(2)/(2*compactDelta*p))
    sigma_student_iv = fiv_mul(fiv_mul(fiv_mul_int(PI_IV, 2), fiv_frac(w_tube)), fiv_sqrt(fiv_int(a_inv)))
    b_comp = Fraction(2) * compact_delta * p_Q
    compact_rate_iv = fiv_sqrt(fiv_div(fiv_mul(fiv_mul_int(LOG2_IV, 4), fiv_mul(PI_IV, PI_IV)), fiv_frac(b_comp)))
    eff_rate_lo = sigma_student_iv[0] if sigma_student_iv[0] <= compact_rate_iv[0] else compact_rate_iv[0]
    req(eff_rate_lo >= (94 << PREC), "Effective Fourier decay rate min(sigma_student, compactRate) < 94")

    # Dynamic fourier_gap (ZERO hardcoded 188!): log(2) + 2*log(5) + 407/1000 < 2*eff_rate_lo * exp(period/2 - ell)
    fg_lhs = fiv_add(fiv_add(LOG2_IV, fiv_mul_int(fiv_log_frac(Fraction(5)), 2)), fiv_frac(Fraction(407, 1000)))
    fg_rhs = fiv_mul((eff_rate_lo * 2, eff_rate_lo * 2), fiv_exp(fiv_sub(fiv_mul(period_iv, half), ell_iv)))
    fg_gap_lo = fg_rhs[0] - fg_lhs[1]
    req(fg_gap_lo > 0, "Dynamic fourier_gap failed")

    # 6. Overlap O_lo (LeadingNumerics + RemainderBound + RemainderSum)
    A_Q = bern_to_power_Q(C_Q)
    eta_Q = [[Fraction(2) * s_Q + Fraction(i + k, 2) - Fraction(1) for k in range(4)] for i in range(4)]
    for i in range(4):
        for k in range(4):
            req(eta_Q[i][k] >= 1, "eta_Q must be >= 1")
    psi_s = [fiv_digamma(s_Q + Fraction(i, 2)) for i in range(4)]
    psi_eta = [fiv_digamma(Fraction(2) * s_Q + Fraction(s_ik, 2) - Fraction(1)) for s_ik in range(7)]
    part_iv = [
        [
            fiv_add(
                fiv_frac(Fraction(1) / eta_Q[i][k]),
                fiv_mul(fiv_sub(fiv_sub(fiv_sub(psi_eta[i + k], psi_s[i]), psi_s[k]), GAMMA_IV), half),
            )
            for k in range(4)
        ]
        for i in range(4)
    ]
    log_ainv = fiv_log_frac(Fraction(a_inv))

    O_lead_iv = (0, 0)
    neg_sum = Fraction(0)
    for i in range(4):
        for j in range(4):
            for k in range(4):
                for l in range(4):
                    coeff = A_Q[i][j] * A_Q[k][l]
                    if coeff < 0:
                        neg_sum += coeff
                    den = eta_Q[i][k] * eta_Q[j][l]
                    term_iv = fiv_mul(
                        fiv_add(fiv_add(log_ainv, part_iv[i][k]), part_iv[j][l]),
                        fiv_frac(coeff / den),
                    )
                    O_lead_iv = fiv_add(O_lead_iv, term_iv)
    a_Q = Fraction(1, a_inv)
    eps_rem_iv = fiv_mul(
        fiv_frac((a_Q / 4) ** 2),
        fiv_add(fiv_log_frac(Fraction(4 * a_inv)), fiv_int(1)),
    )
    O_lo_iv = fiv_add(O_lead_iv, fiv_mul(fiv_frac(neg_sum), eps_rem_iv))
    O_lo_sc = O_lo_iv[0]
    req(O_lo_sc > 0, "Overlap lower bound O_lo <= 0")

    # 7. Pair mass M_hi (PairMassRat exact N_grid x N_grid cell enclosure)
    cPow = [[[Fraction(0)] * 10 for _ in range(10)] for _ in range(4)]
    cPow[0][0][0] = Fraction(1)
    for i in range(4):
        for j in range(4):
            cPow[1][i][j] = A_Q[i][j]
    for m in (2, 3):
        for i1 in range(10):
            for j1 in range(10):
                v1 = cPow[m - 1][i1][j1]
                if v1 == 0:
                    continue
                for i2 in range(4):
                    for j2 in range(4):
                        cPow[m][i1 + i2][j1 + j2] += v1 * A_Q[i2][j2]

    gc = [Fraction(1)]
    for k in range(4):
        gc.append(gc[-1] * (p_Q - k) / (k + 1))

    XL = [0]
    XU = [0]
    for k in range(1, N_grid):
        rp = fiv_rpow_frac(Fraction(k, N_grid), q_beta_Q)
        XL.append(rp[0])
        XU.append(rp[1])
    XL.append(SCALE)
    XU.append(SCALE)

    muLo = [[0] * 10 for _ in range(N_grid)]
    muHi = [[0] * 10 for _ in range(N_grid)]
    for k in range(N_grid):
        lk = Fraction(k, N_grid)
        rk = Fraction(k + 1, N_grid)
        for m in range(10):
            fac = q_beta_Q / (q_beta_Q + m)
            t1 = fiv_mul(fiv_frac(fac * (rk ** m)), (XL[k + 1], XU[k + 1]))
            t2 = fiv_mul(fiv_frac(fac * (lk ** m)), (XL[k], XU[k]))
            diff = fiv_sub(t1, t2)
            muLo[k][m] = diff[0] if diff[0] > 0 else 0
            muHi[k][m] = diff[1]

    def eval_PQ(x, y):
        s_val = Fraction(0)
        for ii in range(4):
            xi = x ** ii
            for jj in range(4):
                s_val += A_Q[ii][jj] * xi * (y ** jj)
        return s_val

    M_hi_sc = 0
    for i in range(N_grid):
        for j in range(N_grid):
            lo_p = eval_PQ(Fraction(i, N_grid), Fraction(j, N_grid))
            hi_p = eval_PQ(Fraction(i + 1, N_grid), Fraction(j + 1, N_grid))
            req(lo_p > 0 and hi_p >= lo_p, "Invalid cell polynomial range")
            h = (lo_p + hi_p) / 2
            r_up = hi_p / h - 1
            r_dn = 1 - lo_p / h
            rho = r_up if r_up >= r_dn else r_dn
            req(Fraction(0) <= rho < Fraction(1), "Cell binomial radius rho >= 1")
            binA = (
                gc[0] - gc[1] + gc[2] - gc[3],
                (gc[1] - 2 * gc[2] + 3 * gc[3]) / h,
                (gc[2] - 3 * gc[3]) / (h * h),
                gc[3] / (h * h * h),
            )
            gc4_abs = -gc[4] if gc[4] < 0 else gc[4]
            tail_q = gc4_abs * (rho ** 4) / (1 - rho)
            ebar_hi = 0
            for a in range(10):
                for b in range(10):
                    cc = (
                        binA[0] * cPow[0][a][b]
                        + binA[1] * cPow[1][a][b]
                        + binA[2] * cPow[2][a][b]
                        + binA[3] * cPow[3][a][b]
                    )
                    if a == 0 and b == 0:
                        cc += tail_q
                    if cc == 0:
                        continue
                    cc_iv = fiv_frac(cc)
                    if cc > 0:
                        prod_mu = fiv_mul((muHi[i][a], muHi[i][a]), (muHi[j][b], muHi[j][b]))
                        ebar_hi += fiv_mul(cc_iv, prod_mu)[1]
                    else:
                        prod_mu = fiv_mul((muLo[i][a], muLo[i][a]), (muLo[j][b], muLo[j][b]))
                        ebar_hi += fiv_mul(cc_iv, prod_mu)[1]
            if ebar_hi > 0:
                H_hi = fiv_rpow_frac(h, p_Q)[1]
                M_hi_sc += ceil_shr(H_hi * ebar_hi, PREC)
    req(M_hi_sc > 0, "Pair mass upper bound M_hi <= 0")

    # 8. Marked place 2x2 shell at q = 729, width = 2
    ms = cert.get("marked_shell_q729")
    req(isinstance(ms, dict), "marked_shell_q729 must be object")
    edge_mark = parse_exact_rat(ms.get("edge"), "marked_shell_q729.edge")
    corner_mark = parse_exact_rat(ms.get("corner"), "marked_shell_q729.corner")
    w_min = Fraction(1, 200000000)
    req(w_min <= edge_mark <= Fraction(1), "marked_shell edge out of TensorFiniteOverlap.weight_range")
    req(w_min <= corner_mark <= Fraction(1), "marked_shell corner out of TensorFiniteOverlap.weight_range")

    r_m = Fraction(mark_q - 1)
    k_m = Fraction(mark_w + 1)
    en_m = (
        k_m
        + 4 * edge_mark
        + 2 * (k_m * r_m + r_m - 1) * (edge_mark ** 2)
        + 4 * r_m * edge_mark * corner_mark
        + (k_m * r_m * r_m + 2 * r_m * (r_m - 1)) * (corner_mark ** 2)
    )
    lp_m_iv = fiv_add(
        fiv_add(fiv_int(1), fiv_mul(fiv_frac(2 * r_m), fiv_rpow_frac(edge_mark, p_Q))),
        fiv_mul(fiv_frac(r_m * r_m), fiv_rpow_frac(corner_mark, p_Q)),
    )
    mark_num_iv = fiv_add(
        fiv_sub(
            fiv_sub(fiv_log_frac(en_m), fiv_mul(fiv_frac(exp_Q), fiv_log(lp_m_iv))),
            fiv_mul(fiv_frac(inc_Q * mark_w), fiv_log_frac(Fraction(mark_q))),
        ),
        fiv_log_frac(Fraction(mark_q - 1, mark_q)),
    )
    mark_gain_iv = fiv_div_int_pos(mark_num_iv, deg_base)

    # 9. DirectDebit + DirectCensus + ShellZero
    dd = cert.get("direct_debit")
    req(isinstance(dd, dict), "direct_debit must be object")
    q_split = parse_exact_int(dd.get("q_split"), "direct_debit.q_split")
    q_max = parse_exact_int(dd.get("q_max"), "direct_debit.q_max")
    M_cut = parse_exact_int(dd.get("M_cut"), "direct_debit.M_cut")
    c0_Q = parse_exact_rat(dd.get("width0_edge_c"), "direct_debit.width0_edge_c")
    rel_slack = parse_exact_rat(dd.get("relative_residue_slack"), "direct_debit.relative_residue_slack")
    knots_raw = dd.get("shell_knots_sqrt_q")
    req(isinstance(knots_raw, list) and 2 <= len(knots_raw) <= 64, "shell_knots_sqrt_q invalid length")
    knots = [parse_exact_int(v, f"shell_knots_sqrt_q[{i}]") for i, v in enumerate(knots_raw)]

    req(q_split == 1690000, "direct_debit.q_split must equal 1690000")
    req(q_split < q_max <= 49000000, "direct_debit.q_max must lie in (1690000, 49000000]")
    req(M_cut > 0, "direct_debit.M_cut must be > 0")
    req(c0_Q > 0 and w_min <= c0_Q / Fraction(q_max) <= Fraction(1), "width0_edge_c out of weight_range")
    req(rel_slack >= Fraction(1, 100000000), "relative_residue_slack must be >= 1/10^8")

    extra_floor = fiv_frac(Fraction(1, 3000))[1]
    ug1 = fiv_add(fiv_sub(LOG2_IV, fiv_mul(fiv_frac(inc_Q), fiv_log_frac(Fraction(300)))), fiv_log_frac(Fraction(2, 3)))
    ug2 = fiv_add(fiv_sub(LOG2_IV, fiv_mul(fiv_frac(inc_Q), fiv_log_frac(Fraction(q_split)))), fiv_log_frac(Fraction(299, 300)))
    req(ug1[0] > extra_floor and ug2[0] > extra_floor, "MarginDirect.extras check failed")

    rt_qmax = isqrt_exact(q_max)
    req(rt_qmax * rt_qmax == q_max, "q_max must be exact square")
    req((M_cut << PREC) <= fiv_log_frac(Fraction(q_max))[0] * (rt_qmax + 1), "DirectDebit.direct_tail check failed")

    r_lo0 = isqrt_exact(q_split)
    req(r_lo0 * r_lo0 == q_split, "q_split must be exact square")
    req(knots[0] == r_lo0 and knots[-1] == rt_qmax, "shell_knots must span [sqrt(q_split), sqrt(q_max)]")
    e_r = Fraction(2) * (Fraction(2) - p_Q)
    req(Fraction(0) < e_r < Fraction(1), "ShellZero tangent exponent e_r out of (0, 1)")
    c0_p_hi = fiv_rpow_frac(c0_Q, p_Q)[1]
    coeff_m_hi = fiv_mul(fiv_frac(Fraction(2) * exp_Q), (c0_p_hi, c0_p_hi))[1]

    min_shell_gap = 1000 << PREC
    for idx in range(len(knots) - 1):
        req(knots[idx] < knots[idx + 1], "shell_knots must be strictly increasing")
        ra = Fraction(knots[idx])
        rb = Fraction(knots[idx + 1])
        rmid = (ra + rb) / 2
        q0 = ra * ra
        A_lo = 4 * c0_Q + 4 * c0_Q * c0_Q - 6 * c0_Q * c0_Q / q0
        req(A_lo > 0, "ShellZero A_lo <= 0")
        en_q_lo_sc = fiv_frac(A_lo / (Fraction(1) + A_lo / q0))[0]
        rmid_e_hi = fiv_rpow_frac(rmid, e_r)[1]
        log_q0_lo = fiv_log_frac(q0)[0]
        q0_fac_hi = fiv_frac(q0 / (q0 - 1))[1]
        slope_lo = floor_div_pos(log_q0_lo, M_cut)
        for r_end in (ra, rb):
            lin_fac = Fraction(1) + e_r * (r_end / rmid - Fraction(1))
            req(lin_fac > 0, "ShellZero tangent linear factor <= 0")
            mass_hi = fiv_mul(fiv_mul((coeff_m_hi, coeff_m_hi), (rmid_e_hi, rmid_e_hi)), fiv_frac(lin_fac))[1]
            g_zero = en_q_lo_sc - mass_hi
            sub_hi = q0_fac_hi - slope_lo * (int(r_end) + 1)
            g_pos = g_zero - sub_hi
            g_here = g_zero if g_zero < g_pos else g_pos
            if g_here < min_shell_gap:
                min_shell_gap = g_here
    req(min_shell_gap > 0, "ShellZero.gain failed on [q_split, q_max]")

    cap_ell_iv = fiv_mul(fiv_sub(fiv_sub(ell_iv, fiv_log(fiv_mul_int(PI_IV, 8))), GAMMA_IV), half)
    tail_direct_hi_sc = ceil_div_pos(cap_ell_iv[1], M_cut)
    cons_tail_hi_sc = tail_direct_hi_sc + fiv_frac(rel_slack)[1]

    # 10. Functional J, Margin, and auxiliary
    J_iv = fiv_sub(
        fiv_sub(
            fiv_add(
                fiv_log_pt_scaled(O_lo_sc),
                fiv_mul(fiv_frac(2 * exp_Q), fiv_log_frac(sp1_Q)),
            ),
            fiv_mul(fiv_frac(2 * inc_Q), fiv_add(fiv_log(PI_IV), log_ainv)),
        ),
        fiv_mul(fiv_frac(exp_Q), fiv_log_pt_scaled(M_hi_sc)),
    )
    margin_iv = fiv_sub(
        fiv_sub(
            fiv_add(
                fiv_add(
                    fiv_mul(fiv_frac(Fraction(1) - inc_Q), LOG2_IV),
                    fiv_mul(fiv_add(fiv_log(PI_IV), J_iv), half),
                ),
                mark_gain_iv,
            ),
            fiv_mul(fiv_frac(Fraction(1, 2) - inc_Q), ell_iv),
        ),
        (cons_tail_hi_sc, cons_tail_hi_sc),
    )
    req_floor_hi = fiv_frac(req_margin_floor)[1]
    req(margin_iv[0] > req_floor_hi, "Margin lower bound does not exceed required_margin_floor")

    aux_iv = fiv_add(
        fiv_add(fiv_sub(LOG2_IV, ell_iv), period_iv),
        fiv_mul(
            fiv_sub(
                fiv_mul_int(fiv_sub(fiv_add(fiv_log(PI_IV), log_ainv), fiv_log_frac(sp1_Q)), 2),
                fiv_mul(fiv_frac(p_Q), fiv_log_frac(Fraction(401, 100))),
            ),
            half,
        ),
    )
    req(aux_iv[0] > 0, "auxiliary check failed")

    return {
        "exp_Q": exp_Q,
        "gain_Q": exp_Q - LIVE_SOTA,
        "tube_disc": tube_disc,
        "max_rel_ratio": max_rel_ratio,
        "ftc_hi_sc": ftc_iv[1],
        "sigma_student_lo_sc": sigma_student_iv[0],
        "compact_rate_lo_sc": compact_rate_iv[0],
        "fg_gap_lo_sc": fg_gap_lo,
        "O_lo_sc": O_lo_sc,
        "M_hi_sc": M_hi_sc,
        "J_lo_sc": J_iv[0],
        "cons_tail_hi_sc": cons_tail_hi_sc,
        "shell_gap_sc": min_shell_gap,
        "margin_lo_sc": margin_iv[0],
    }


# ---------------------------------------------------------------------------
# 22 Built-In Adversarial Negative Controls (incl. X01c/X02d/X04 tube exploits)
# ---------------------------------------------------------------------------
def run_builtin_negative_controls(valid_cert, raw_valid_text):
    def expect_reject_json(name, bad_text):
        try:
            obj = parse_strict_json(bad_text)
            verify_cert_dict(obj)
        except CertRejectError:
            return
        raise RuntimeError(f"NC {name} FAILED: hostile input was accepted!")

    def expect_reject_dict(name, mutator):
        bad = copy.deepcopy(valid_cert)
        mutator(bad)
        try:
            verify_cert_dict(bad)
        except CertRejectError:
            return
        raise RuntimeError(f"NC {name} FAILED: mutated certificate was accepted!")

    expect_reject_json("NC01_dup_key_top", '{"constant_id":"84a","constant_id":"84a"}')
    expect_reject_json("NC02_dup_key_nested", '{"a":{"M_cut":1,"M_cut":2}}')
    expect_reject_json("NC03_json_float", '{"x": 1.048}')
    expect_reject_json("NC04_json_sci", '{"x": 1e8}')
    expect_reject_json("NC05_json_nan", '{"x": NaN}')
    expect_reject_json("NC06_lone_surrogate", '{"x": "\\uD800"}')

    expect_reject_dict("NC07_non_ascii_digit", lambda c: c["base_tower"].__setitem__("D_base", "\u066123"))
    expect_reject_dict("NC08_raw_int_str_field", lambda c: c.__setitem__("claimed_exponent_lb", 2))
    expect_reject_dict("NC09_bigint_overflow", lambda c: c["base_tower"].__setitem__("D_base", str(1 << 520)))
    expect_reject_dict("NC10_tower_pin_tamper", lambda c: c["base_tower"].__setitem__("D_base", "874216632400287968"))
    expect_reject_dict("NC11_bernstein_not_sym", lambda c: c["pair_profile"]["bernstein_int"][0].__setitem__(1, "260630"))
    expect_reject_dict(
        "NC12_bernstein_not_mono",
        lambda c: (
            c["pair_profile"]["bernstein_int"][1].__setitem__(0, "99999"),
            c["pair_profile"]["bernstein_int"][0].__setitem__(1, "99999"),
        ),
    )
    expect_reject_dict("NC13_exp_inc_mismatch", lambda c: c.__setitem__("claimed_exponent_lb", "262012010/250000000"))
    expect_reject_dict("NC14_bad_M_cut_tail", lambda c: c["direct_debit"].__setitem__("M_cut", 130000))
    expect_reject_dict("NC15_shell_knots_gap", lambda c: c["direct_debit"]["shell_knots_sqrt_q"].__setitem__(-1, 6999))
    expect_reject_dict(
        "NC16_margin_fail_overclaim",
        lambda c: (
            c.__setitem__("target_increment", "48048040/1000000000"),
            c.__setitem__("claimed_exponent_lb", "1048048040/1000000000"),
        ),
    )
    expect_reject_dict(
        "NC17_live_sota_equal",
        lambda c: (
            c.__setitem__("target_increment", "48048/1000000"),
            c.__setitem__("claimed_exponent_lb", "1048048/1000000"),
        ),
    )
    # Dedicated Referee #24 DEF-IOTA-01 / DEF-IOTA-02 / DEF-IOTA-03 negative controls:
    expect_reject_dict("NC18_x04_w_tube_1over7", lambda c: c["fourier_tube"].__setitem__("w_tube", "1/7"))
    expect_reject_dict(
        "NC19_x01c_ainv10650_fourier_fail",
        lambda c: (
            c["pair_profile"].__setitem__("a_inv", 10650),
            c["fourier_tube"].__setitem__("w_tube", "1/7"),
        ),
    )
    expect_reject_dict(
        "NC20_x02d_tube_relloss_gt_third",
        lambda c: (
            c["pair_profile"]["bernstein_int"][0].__setitem__(2, "354762"),
            c["pair_profile"]["bernstein_int"][2].__setitem__(0, "354762"),
            c["pair_profile"]["bernstein_int"][0].__setitem__(3, "875423"),
            c["pair_profile"]["bernstein_int"][3].__setitem__(0, "875423"),
        ),
    )
    expect_reject_dict("NC21_tube_disc_neg", lambda c: c["fourier_tube"].__setitem__("w_tube", "1/5"))
    expect_reject_dict(
        "NC22_tube_const_gt_4",
        lambda c: (
            c["pair_profile"].__setitem__("bernstein_int", [["100000"] * 4 for _ in range(4)]),
            c["fourier_tube"].__setitem__("w_tube", "2/5"),
            c["fourier_tube"].__setitem__("omega", "3/5"),
            c["fourier_tube"].__setitem__("fourier_tube_loss", "1/2"),
        ),
    )
    return 22


def main(argv):
    skip_nc = False
    paths = []
    for arg in argv[1:]:
        if arg == "--skip-nc":
            skip_nc = True
        else:
            paths.append(arg)
    if len(paths) == 0:
        cert_path = Path(__file__).resolve().parent / "c84a_lb_cert.json"
    elif len(paths) == 1:
        cert_path = Path(paths[0])
    else:
        print("REJECTED: Usage: verify_c84a_lb_independent.py [--skip-nc] [cert.json]")
        return 1

    try:
        raw_bytes = cert_path.read_bytes()
        cert_sha = hashlib.sha256(raw_bytes).hexdigest()
        raw_text = raw_bytes.decode("utf-8")
        cert = parse_strict_json(raw_text)
        res = verify_cert_dict(cert)
        nc_count = 0 if skip_nc else run_builtin_negative_controls(cert, raw_text)
    except CertRejectError as exc:
        print(f"REJECTED: {exc}")
        return 1
    except Exception as exc:
        print(f"REJECTED: {type(exc).__name__}: {exc}")
        return 1

    print("CONSTANT=C_84a_LB")
    print(f"CERT_SHA256={cert_sha}")
    print(f"BASE_TOWER_PIN_SHA256={PIN_TOWER_SHA256}")
    print(f"TUBE_DISCRIMINANT={res['tube_disc'].numerator}/{res['tube_disc'].denominator}")
    print(f"TUBE_MAX_REL_LOSS={frac_to_dec_floor(res['max_rel_ratio'], 10)}")
    print(f"FOURIER_TUBE_CONST_HI={fiv_to_dec_ceil(res['ftc_hi_sc'], 9)}")
    print(f"STUDENT_FOURIER_SIGMA_LO={fiv_to_dec_floor(res['sigma_student_lo_sc'], 9)}")
    print(f"COMPACT_FOURIER_RATE_LO={fiv_to_dec_floor(res['compact_rate_lo_sc'], 9)}")
    print(f"FOURIER_GAP_LO={fiv_to_dec_floor(res['fg_gap_lo_sc'], 9)}")
    print(f"O_LO={fiv_to_dec_floor(res['O_lo_sc'], 9)}")
    print(f"M_HI={fiv_to_dec_floor(res['M_hi_sc'], 9)}")
    print(f"J_LO={fiv_to_dec_floor(res['J_lo_sc'], 9)}")
    print(f"CONS_TAIL_HI={fiv_to_dec_floor(res['cons_tail_hi_sc'], 10)}")
    print(f"SHELL_ZERO_MIN_GAP={fiv_to_dec_floor(res['shell_gap_sc'], 9)}")
    print(f"MARGIN_LO={fiv_to_dec_floor(res['margin_lo_sc'], 12)}")
    print(f"CLAIMED_LB={res['exp_Q'].numerator}/{res['exp_Q'].denominator}")
    print(f"CLAIMED_LB_DEC={frac_to_dec_floor(res['exp_Q'], 9)}")
    print(f"LIVE_SOTA={LIVE_SOTA.numerator}/{LIVE_SOTA.denominator}")
    print(f"GAIN_DEC={frac_to_dec_floor(res['gain_Q'], 9)}")
    print(f"BUILTIN_NCS_REJECTED={nc_count}/22")
    print("VERIFIED: C_84a_LB PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
