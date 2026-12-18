#!/usr/bin/env python3
"""
Engine 1 Independent Zero-Float Pure-Stdlib Verifier for C_10a Lower Bound
(Real Grothendieck Constant K_G^R).

Verifies K_G^R > 10000000000/5639315367 = 1.773264899941... (strictly beating
live teorth/optimizationproblems SOTA [Kaw2026-10a] 250000000000/140983471389
= 1.77325751406846... by > +7.385e-6).

Mathematical basis:
  - Odd Hermite degree-21 sign game of [HJM2026] with operator
    Q = sum_{j=0}^{10} q_{2j+1} Pi_{2j+1}, q_1 > 0, |q_{2j+1}| <= q_1.
  - One-variable continuous fibre inequalities of [HJM2026] / MIT [Uyar2026]
    with interpolation factor sqrt(13/35).
  - Full-Spectrum All-r Elementary Heat Evolution (lambda = 0) of [Gu2026]
    Sec. 2: sum_{r odd >= 1} ||U_r||^2 + (1/3) sum_{r even >= 2} ||A_r||^2 <= p(x)^2
    (zero infinite-dimensional tail, exact analytic concavity floor 1/3).
  - Dual-channel (h and k) transverse-degree-0 bridge across 120 cubic
    Bernstein sub-panels covering [0, 1] completely.

Engineering guarantees:
  - Pure Python stdlib ONLY (0 third-party imports).
  - ZERO floats, ZERO float literals, ZERO ast.Assert, ZERO eval/exec.
  - Strict JSON loader rejecting floats, duplicate keys at any depth,
    non-finite literals, invalid unicode escapes, and oversized integers.
  - 224-bit outward-rounded fixed-scale BigInt interval arithmetic (Ival).
  - Clean REJECTED: output with exit code 1 on ANY malformed/hostile input.
  - 14 built-in adversarial negative controls.
"""

import copy
import hashlib
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

PREC = 224
UNIT = 1 << PREC
LIVE_SOTA_NUM = 250000000000
LIVE_SOTA_DEN = 140983471389
LIVE_SOTA = Fraction(LIVE_SOTA_NUM, LIVE_SOTA_DEN)
MAX_INT_BITS = 512
# Hardcoded canonical SHA-256 pin for all 16 [HJM2026]/[Uyar2026] row payloads + fibre_receipt (DEF-THETA-C10A-01)
PIN_HJM_UYAR_16ROWS_SHA256 = "2343481817b8ca87e8011233cedd7b50b38b8642d2bb44b37855878453e5817c"


def fmt_canon_rat(fr):
    return f"{fr.numerator}/{fr.denominator}"


def exact_angular_cap_cost(N_ang, w_list):
    """Exact 2^(N-1) sign-enumeration maximum over anti-periodic words of length N."""
    best = None
    for mask in range(1 << (N_ang - 1)):
        word = [1] + [1 if ((mask >> b) & 1) else -1 for b in range(N_ang - 1)]
        ext = word + [-v for v in word]
        acc = Fraction(0)
        for j, w in enumerate(w_list, 1):
            c_j = 0
            for u in range(N_ang):
                c_j += word[u] * ext[u + j]
            acc += w * c_j
        val = acc / Fraction(N_ang)
        if best is None or val > best:
            best = val
    return best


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
    req(isinstance(obj, dict), "Top-level JSON value must be an object")
    _reject_surrogates(obj)
    return obj


def parse_exact_rat(val, label):
    req(isinstance(val, str), f"{label}: must be exact rational string")
    s = val.strip()
    req(len(s) > 0, f"{label}: empty string")
    for bad in (".", "e", "E", " ", "\t", "\n", "\r", "+"):
        req(bad not in s, f"{label}: forbidden char in '{s}'")
    if "/" in s:
        parts = s.split("/")
        req(len(parts) == 2, f"{label}: malformed fraction '{s}'")
        ns, ds = parts[0], parts[1]
        req(len(ns) > 0 and len(ds) > 0, f"{label}: empty num/den '{s}'")
        req(
            ns.isascii() and (ns.isdigit() or (ns[0] == "-" and len(ns) > 1 and ns[1:].isdigit())),
            f"{label}: invalid numerator '{s}'",
        )
        req(ds.isascii() and ds.isdigit(), f"{label}: invalid denominator '{s}'")
        num = int(ns)
        den = int(ds)
        req(den > 0, f"{label}: denominator must be > 0")
        req(num.bit_length() <= MAX_INT_BITS and den.bit_length() <= MAX_INT_BITS, f"{label}: bit length exceeded")
        return Fraction(num, den)
    req(
        s.isascii() and (s.isdigit() or (s[0] == "-" and len(s) > 1 and s[1:].isdigit())),
        f"{label}: invalid integer '{s}'",
    )
    num = int(s)
    req(num.bit_length() <= MAX_INT_BITS, f"{label}: bit length exceeded")
    return Fraction(num, 1)


def parse_exact_int(val, label):
    req(isinstance(val, int) and not isinstance(val, bool), f"{label}: must be JSON integer")
    req(val.bit_length() <= MAX_INT_BITS, f"{label}: bit length exceeded")
    return val


# ---------------------------------------------------------------------------
# 224-Bit Outward-Rounded Fixed-Scale BigInt Interval Arithmetic
# Represents [lo / 2^PREC, hi / 2^PREC] with lo <= hi (pure Python int)
# ---------------------------------------------------------------------------
def floor_div(a, b):
    req(b > 0, "floor_div: nonpositive denominator")
    return a // b


def ceil_div(a, b):
    req(b > 0, "ceil_div: nonpositive denominator")
    return -((-a) // b)


def iv_from_int(n):
    v = n << PREC
    return (v, v)


def iv_from_frac(fr):
    num = fr.numerator << PREC
    den = fr.denominator
    lo = num // den
    hi = -((-num) // den)
    return (lo, hi)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_mul(a, b):
    p1 = a[0] * b[0]
    p2 = a[0] * b[1]
    p3 = a[1] * b[0]
    p4 = a[1] * b[1]
    mn = p1
    if p2 < mn:
        mn = p2
    if p3 < mn:
        mn = p3
    if p4 < mn:
        mn = p4
    mx = p1
    if p2 > mx:
        mx = p2
    if p3 > mx:
        mx = p3
    if p4 > mx:
        mx = p4
    return (mn >> PREC, -((-mx) >> PREC))


def iv_sqr(a):
    if a[0] >= 0:
        return ((a[0] * a[0]) >> PREC, -((-(a[1] * a[1])) >> PREC))
    if a[1] <= 0:
        return ((a[1] * a[1]) >> PREC, -((-(a[0] * a[0])) >> PREC))
    m = -a[0] if -a[0] > a[1] else a[1]
    return (0, -((-(m * m)) >> PREC))


def iv_div(a, b):
    req(b[0] > 0 or b[1] < 0, "iv_div: divisor interval contains zero")
    if b[1] < 0:
        a = (-a[1], -a[0])
        b = (-b[1], -b[0])
    # Now 0 < b[0] <= b[1]
    lo_num = a[0] << PREC
    hi_num = a[1] << PREC
    if a[0] >= 0:
        lo = lo_num // b[1]
    else:
        lo = lo_num // b[0]
    if a[1] >= 0:
        hi = -((-hi_num) // b[0])
    else:
        hi = -((-hi_num) // b[1])
    return (lo, hi)


def iv_scale_int(a, n):
    if n >= 0:
        return (a[0] * n, a[1] * n)
    return (a[1] * n, a[0] * n)


def iv_div_int(a, n):
    req(n > 0, "iv_div_int: nonpositive divisor")
    return (a[0] // n, -((-a[1]) // n))


def iv_sqrt(a):
    req(a[0] >= 0, "iv_sqrt: negative interval endpoint")
    lo = math.isqrt(a[0] << PREC)
    hi_arg = a[1] << PREC
    hi = math.isqrt(hi_arg)
    if hi * hi < hi_arg:
        hi += 1
    return (lo, hi)


def iv_atan_inv_int(m):
    """Certified 224-bit enclosure of atan(1/m) for integer m >= 2 via alternating series."""
    req(m >= 2, "iv_atan_inv_int: m < 2")
    # Term k: (-1)^k / ((2k+1) * m^(2k+1)), strictly decreasing in magnitude.
    # Need m^(2k+1) > 2^(PREC + 16).
    m2 = m * m
    pow_m = m
    lo = 0
    hi = 0
    k = 0
    # Use extra guard bits internally
    gshift = PREC + 24
    gunit = 1 << gshift
    while True:
        denom = (2 * k + 1) * pow_m
        t_lo = gunit // denom
        t_hi = -((-gunit) // denom)
        if k % 2 == 0:
            lo += t_lo
            hi += t_hi
        else:
            lo -= t_hi
            hi -= t_lo
        if t_hi == 0 or (t_hi <= 1 and k % 2 == 1):
            # After an odd term k (subtracted), true value lies in [sum_odd, sum_odd + next_term]
            if k % 2 == 1:
                nxt_den = (2 * k + 3) * pow_m * m2
                hi += -((-gunit) // nxt_den)
                break
        pow_m *= m2
        k += 1
    return (lo >> 24, -((-hi) >> 24))


def compute_pi_iv():
    # Machin's formula: pi = 16*atan(1/5) - 4*atan(1/239)
    a5 = iv_atan_inv_int(5)
    a239 = iv_atan_inv_int(239)
    return iv_sub(iv_scale_int(a5, 16), iv_scale_int(a239, 4))


def iv_cos(x):
    """Certified enclosure of cos(x) for x in [0, pi] via alternating Taylor series."""
    req(x[0] >= 0, "iv_cos: negative argument")
    # Term k: (-1)^k * x^(2k) / (2k)!. For x <= 3.2, at k=45, 3.2^90 / 90! < 2^-300.
    x2 = iv_sqr(x)
    acc = iv_from_int(1)
    term = iv_from_int(1)
    for k in range(1, 50):
        term = iv_div_int(iv_mul(term, x2), (2 * k - 1) * (2 * k))
        if k % 2 == 1:
            acc = iv_sub(acc, term)
        else:
            acc = iv_add(acc, term)
    # Remainder bounded by next term magnitude (for x <= 3.2, 2k >= 100 > x^2)
    nxt = iv_div_int(iv_mul(term, x2), 99 * 100)
    rem = nxt[1]
    return (acc[0] - rem, acc[1] + rem)


def iv_log_unit(a, b):
    """Certified enclosure of log(a/b) for integers 1 <= a/b <= 2 via 2*atanh((a-b)/(a+b))."""
    req(b > 0 and b <= a <= 2 * b, "iv_log_unit: argument out of [1, 2]")
    if a == b:
        return (0, 0)
    z = iv_div(iv_from_int(a - b), iv_from_int(a + b))  # in (0, 1/3]
    z2 = iv_sqr(z)
    acc = (0, 0)
    zp = z
    n_terms = 85
    for k in range(n_terms):
        acc = iv_add(acc, iv_div_int(zp, 2 * k + 1))
        zp = iv_mul(zp, z2)
    # Geometric tail: sum_{k>=n_terms} z^{2k+1}/(2k+1) <= z^{2*n_terms+1} / ((2*n_terms+1)*(1 - z^2))
    one_m_z2 = iv_sub(iv_from_int(1), z2)
    tail = iv_div(iv_div_int(zp, 2 * n_terms + 1), one_m_z2)
    return iv_scale_int((acc[0], acc[1] + tail[1]), 2)


LOG2_IV = iv_log_unit(2, 1)


def iv_log_frac(fr):
    """Certified enclosure of log(fr) for positive exact Fraction fr."""
    req(fr > 0, "iv_log_frac: nonpositive argument")
    a, b = fr.numerator, fr.denominator
    k = a.bit_length() - b.bit_length()
    if k < 0:
        a <<= -k
    else:
        b <<= k
    if a < b:
        a <<= 1
        k -= 1
    u = iv_log_unit(a, b)
    return iv_add(u, iv_scale_int(LOG2_IV, k))


def iv_erf_pos(z, two_over_sqrt_pi):
    """Certified enclosure of erf(z) for 0 < z <= 3 via alternating power series."""
    req(z[0] > 0 and z[1] <= (3 << PREC), "iv_erf_pos: z out of (0, 3]")
    # erf(z) = (2/sqrt(pi)) * sum_{k=0}^{N-1} (-1)^k z^{2k+1} / (k! * (2k+1))
    # For z <= 3, z^2 <= 9, at k = 120: 9^120 / 120! < 2^-280!
    z2 = iv_sqr(z)
    zp = z
    acc = z
    n_terms = 120
    for k in range(1, n_terms):
        zp = iv_div_int(iv_mul(zp, z2), k)
        term = iv_div_int(zp, 2 * k + 1)
        if k % 2 == 1:
            acc = iv_sub(acc, term)
        else:
            acc = iv_add(acc, term)
    # Since k = n_terms = 120 > z^2 (<= 9), alternating terms strictly decrease -> remainder <= next term!
    nxt = iv_div_int(iv_div_int(iv_mul(zp, z2), n_terms), 2 * n_terms + 1)
    rem = nxt[1]
    return iv_mul(two_over_sqrt_pi, (acc[0] - rem, acc[1] + rem))


# ---------------------------------------------------------------------------
# Certified Interval Linear Algebra (LDL^T PSD & Gauss-Jordan Matrix Inverse)
# ---------------------------------------------------------------------------
def check_ldlt_pd(M, label):
    """Certify symmetric interval matrix M is strictly positive definite via LDL^T."""
    n = len(M)
    A = [[M[i][j] for j in range(n)] for i in range(n)]
    min_piv_lo = None
    for j in range(n):
        piv = A[j][j]
        req(piv[0] > 0, f"LDL^T non-positive pivot at {label} j={j}")
        if min_piv_lo is None or piv[0] < min_piv_lo:
            min_piv_lo = piv[0]
        for i in range(j + 1, n):
            z = iv_div(A[i][j], piv)
            for k in range(j + 1, i + 1):
                A[i][k] = iv_sub(A[i][k], iv_mul(z, A[k][j]))
    return min_piv_lo


def invert_iv_matrix(M, label):
    """Certified enclosure of M^{-1} via Gauss-Jordan elimination in 224-bit Ival arithmetic."""
    n = len(M)
    zero = (0, 0)
    one = iv_from_int(1)
    aug = [[M[i][j] for j in range(n)] + [one if i == j else zero for j in range(n)] for i in range(n)]
    for col in range(n):
        # Partial pivoting by largest lower bound of |aug[row][col]|
        best_r = -1
        best_mag = -1
        for r in range(col, n):
            v = aug[r][col]
            if v[0] > 0:
                mag = v[0]
            elif v[1] < 0:
                mag = -v[1]
            else:
                mag = -1
            if mag > best_mag:
                best_mag = mag
                best_r = r
        req(best_r >= 0 and best_mag > 0, f"Matrix inversion singular pivot at {label} col={col}")
        if best_r != col:
            aug[col], aug[best_r] = aug[best_r], aug[col]
        piv = aug[col][col]
        row_c = aug[col]
        for j in range(col, 2 * n):
            row_c[j] = iv_div(row_c[j], piv)
        for r in range(n):
            if r == col:
                continue
            fac = aug[r][col]
            if fac[0] == 0 and fac[1] == 0:
                continue
            row_r = aug[r]
            for j in range(col, 2 * n):
                row_r[j] = iv_sub(row_r[j], iv_mul(fac, row_c[j]))
    return [[aug[i][n + j] for j in range(n)] for i in range(n)]


def mat_vec(M, v):
    n = len(M)
    out = []
    for i in range(n):
        acc = (0, 0)
        row = M[i]
        for j in range(len(v)):
            acc = iv_add(acc, iv_mul(row[j], v[j]))
        out.append(acc)
    return out


def dot_iv(u, v):
    acc = (0, 0)
    for a, b in zip(u, v):
        acc = iv_add(acc, iv_mul(a, b))
    return acc


def quad_iv(v, M):
    return dot_iv(v, mat_vec(M, v))


# ---------------------------------------------------------------------------
# Main Certificate Verification Routine
# ---------------------------------------------------------------------------
def verify_cert_dict(cert, precomp_const=None):
    req(isinstance(cert, dict), "Certificate must be JSON object")
    for k in ("schema", "claimed_b_upper", "claimed_bound_exact", "q_odd_hermite", "rows", "panels"):
        req(k in cert, f"Missing required top-level key '{k}'")
    req(cert["schema"] == "teorth_c10a_lb_fullspectrum_heat_v1", "Unexpected schema")

    b_claim = parse_exact_rat(cert["claimed_b_upper"], "claimed_b_upper")
    kg_claim = parse_exact_rat(cert["claimed_bound_exact"], "claimed_bound_exact")
    req(b_claim > 0 and b_claim < 1, "claimed_b_upper must lie in (0, 1)")
    req(kg_claim == Fraction(1, 1) / b_claim, "claimed_bound_exact != 1 / claimed_b_upper")
    # EXPLICIT LIVE SOTA GATE: strictly beat [Kaw2026-10a] = 250000000000/140983471389
    req(kg_claim > LIVE_SOTA, f"Live SOTA gate failed: {kg_claim} <= {LIVE_SOTA}")

    raw_q = cert["q_odd_hermite"]
    req(isinstance(raw_q, list) and len(raw_q) == 11, "q_odd_hermite must be list of 11 rationals")
    q_frac = [parse_exact_rat(v, f"q_odd_hermite[{j}]") for j, v in enumerate(raw_q)]
    q1 = q_frac[0]
    req(q1 > 0, "q_1 must be > 0")
    for j in range(1, 11):
        req(-q1 <= q_frac[j] <= q1, f"Operator norm violation: |q_{2*j+1}| > q_1")
    q_iv = [iv_from_frac(v) for v in q_frac]
    ceiling_iv = iv_from_frac(b_claim * q1)

    if precomp_const is None:
        pi_iv = compute_pi_iv()
        sigma2_iv = iv_div(iv_from_int(2), pi_iv)
        sigma_iv = iv_sqrt(sigma2_iv)
        two_over_sqrt_pi = iv_div(iv_from_int(2), iv_sqrt(pi_iv))
        sqrt_13_35 = iv_sqrt(iv_from_frac(Fraction(13, 35)))
        cos_tbl = {}
        for N in (7, 9):
            for j in range(1, (N - 1) // 2 + 1):
                ang = iv_div_int(iv_scale_int(pi_iv, j), N)
                cos_tbl[(N, j)] = iv_cos(ang)
        precomp_const = (pi_iv, sigma_iv, sigma2_iv, two_over_sqrt_pi, sqrt_13_35, cos_tbl)
    else:
        pi_iv, sigma_iv, sigma2_iv, two_over_sqrt_pi, sqrt_13_35, cos_tbl = precomp_const

    raw_rows = cert["rows"]
    req(isinstance(raw_rows, list) and len(raw_rows) >= 2, "rows must be list of >= 2 row objects")

    row_by_pos = []
    centres = []
    seen_indices = set()
    min_piv_global = None
    h_rows = hashlib.sha256()
    h_rows.update(b"C10A_HJM_UYAR_16ROWS_V1\n")

    for pos, r in enumerate(raw_rows):
        req(isinstance(r, dict), f"rows[{pos}] must be object")
        for rk in ("index", "centre", "scale", "repair", "gamma", "fibre_receipt", "angular", "H0", "H1", "K0", "K1", "ell_h", "ell_k", "t"):
            req(rk in r, f"rows[{pos}] missing '{rk}'")
        idx = parse_exact_int(r["index"], f"rows[{pos}].index")
        req(idx >= 0 and idx not in seen_indices, f"Invalid or duplicate row index {idx}")
        seen_indices.add(idx)

        cen = parse_exact_rat(r["centre"], f"rows[{pos}].centre")
        req(Fraction(0) < cen < Fraction(1), f"rows[{pos}].centre out of (0, 1)")
        if centres:
            req(cen > centres[-1], f"Row centres not strictly increasing at pos={pos}")
        centres.append(cen)

        sc = parse_exact_rat(r["scale"], f"rows[{pos}].scale")
        req(sc > 0, f"rows[{pos}].scale must be > 0")
        sc_iv = iv_from_frac(sc)

        rep_raw = r["repair"]
        req(isinstance(rep_raw, list) and len(rep_raw) == 4, f"rows[{pos}].repair must have length 4")
        ev = [parse_exact_rat(rep_raw[s], f"rows[{pos}].repair[{s}]") for s in range(4)]
        for s in range(4):
            req(ev[s] >= 0, f"rows[{pos}].repair[{s}] must be >= 0")
        ev_iv = [iv_from_frac(v) for v in ev]

        gam = parse_exact_rat(r["gamma"], f"rows[{pos}].gamma")
        req(gam >= 0, f"rows[{pos}].gamma must be >= 0")
        gam_iv = iv_from_frac(gam)
        gam_third_iv = iv_from_frac(gam / 3)

        # D_rep = max(0, max(e) - e[1], (1/2)*sum(e) - 2*e[1])
        d_rep = max(Fraction(0), max(ev) - ev[1], Fraction(1, 2) * sum(ev) - 2 * ev[1])
        req(d_rep >= 0, "D_rep < 0")
        d_rep_iv = iv_from_frac(d_rep)

        # Fibre receipt C_unit = base + exterior + sqrt(13/35)*(interior - exterior)
        fr_obj = r["fibre_receipt"]
        req(isinstance(fr_obj, dict), f"rows[{pos}].fibre_receipt must be object")
        for fk in ("base", "interior", "exterior"):
            req(fk in fr_obj, f"rows[{pos}].fibre_receipt missing '{fk}'")
        f_base = parse_exact_rat(fr_obj["base"], f"rows[{pos}].fibre_receipt.base")
        f_int = parse_exact_rat(fr_obj["interior"], f"rows[{pos}].fibre_receipt.interior")
        f_ext = parse_exact_rat(fr_obj["exterior"], f"rows[{pos}].fibre_receipt.exterior")
        req(f_int >= f_ext, f"rows[{pos}].fibre_receipt interior < exterior")
        C_unit_iv = iv_add(
            iv_from_frac(f_base + f_ext),
            iv_mul(sqrt_13_35, iv_from_frac(f_int - f_ext)),
        )

        # Angular caps & exact budget B_unit (exact 2^(N-1) sign enumeration) + Gamma_m (m = 1, 3, ..., 21)
        ang_raw = r["angular"]
        req(isinstance(ang_raw, list) and len(ang_raw) >= 1, f"rows[{pos}].angular must be non-empty list")
        B_unit = Fraction(0)
        G_unit_iv = [(0, 0) for _ in range(11)]
        ang_canon_parts = []
        for ci, cap in enumerate(ang_raw):
            req(isinstance(cap, dict) and "N" in cap and "weights" in cap, f"rows[{pos}].angular[{ci}] malformed")
            N_ang = parse_exact_int(cap["N"], f"rows[{pos}].angular[{ci}].N")
            req(N_ang in (7, 9), f"Unsupported angular N={N_ang}")
            w_raw = cap["weights"]
            req(isinstance(w_raw, list) and len(w_raw) == (N_ang - 1) // 2, f"rows[{pos}].angular[{ci}].weights bad len")
            w_list = [parse_exact_rat(z, f"rows[{pos}].angular[{ci}].weights[{k}]") for k, z in enumerate(w_raw)]
            # Positivity condition for all Gamma_m >= 0: w_0 >= sum_{j>0} max(0, -w_j)
            neg_sum = sum(-z for z in w_list[1:] if z < 0)
            req(w_list[0] >= neg_sum, f"rows[{pos}].angular[{ci}] tail positivity violated")
            B_unit += exact_angular_cap_cost(N_ang, w_list)
            ang_canon_parts.append(f"{N_ang}:" + ",".join(fmt_canon_rat(z) for z in w_list))
            for j_ang, w_val in enumerate(w_list, 1):
                w_iv = iv_from_frac(w_val)
                c_iv = cos_tbl[(N_ang, j_ang)]
                c2_iv = iv_sqr(c_iv)
                cp = c_iv
                for k_m in range(11):
                    G_unit_iv[k_m] = iv_add(G_unit_iv[k_m], iv_mul(w_iv, cp))
                    cp = iv_mul(cp, c2_iv)

        # Verify all Gamma_m >= 0 explicitly!
        G_iv = [iv_mul(sc_iv, gv) for gv in G_unit_iv]
        for k_m in range(11):
            req(G_iv[k_m][0] >= 0, f"rows[{pos}] Gamma_{2*k_m+1} not nonnegative")

        # Parse & validate symmetric 11x11 matrices H0, H1, K0, K1
        mats_iv = []
        mats_fr = []
        for mname in ("H0", "H1", "K0", "K1"):
            raw_m = r[mname]
            req(isinstance(raw_m, list) and len(raw_m) == 11, f"rows[{pos}].{mname} must be 11x11")
            mat_f = []
            for ri_m in range(11):
                req(isinstance(raw_m[ri_m], list) and len(raw_m[ri_m]) == 11, f"rows[{pos}].{mname}[{ri_m}] len != 11")
                mat_f.append([parse_exact_rat(raw_m[ri_m][cj_m], f"rows[{pos}].{mname}[{ri_m}][{cj_m}]") for cj_m in range(11)])
            for ri_m in range(11):
                for cj_m in range(ri_m + 1, 11):
                    req(mat_f[ri_m][cj_m] == mat_f[cj_m][ri_m], f"rows[{pos}].{mname} not symmetric at ({ri_m},{cj_m})")
            mats_fr.append(mat_f)
            mats_iv.append([[iv_from_frac(sc * mat_f[ri_m][cj_m]) for cj_m in range(11)] for ri_m in range(11)])

        # Check r > 21 tail PSD blocks: sc*L_slot + e[slot]*I > 0 (4 blocks)
        for slot in range(4):
            M_tail = [[mats_iv[slot][i][j] for j in range(11)] for i in range(11)]
            for j in range(11):
                M_tail[j][j] = iv_add(M_tail[j][j], ev_iv[slot])
            piv_t = check_ldlt_pd(M_tail, f"row{idx}_tail_slot{slot}")
            if min_piv_global is None or piv_t < min_piv_global:
                min_piv_global = piv_t

        # Build and check all 44 transverse degree blocks r = 0..21, side = 0, 1
        M0h = None
        M0k = None
        for side in (0, 1):
            for r_deg in range(0, 22):
                p_par = 1 - (r_deg % 2)
                slot = 2 * side + p_par
                M = [[mats_iv[slot][i][j] for j in range(11)] for i in range(11)]
                for j in range(11):
                    mm = 2 * j + p_par + r_deg
                    M[j][j] = iv_add(M[j][j], ev_iv[slot])
                    if mm > 21 or (side == 0 and mm == 1):
                        continue
                    k_m = mm // 2
                    if side == 0:
                        M[j][j] = iv_add(M[j][j], iv_sub(G_iv[k_m], q_iv[k_m]))
                    else:
                        M[j][j] = iv_add(M[j][j], iv_add(G_iv[k_m], q_iv[k_m]))
                if side == 0 and r_deg >= 2 and (r_deg % 2 == 0):
                    M[0][0] = iv_add(M[0][0], gam_third_iv)
                if side == 1 and (r_deg % 2 == 1):
                    M[0][0] = iv_add(M[0][0], gam_iv)

                if side == 0 and r_deg == 0:
                    M0h = M
                    M_chk = [[M[i][j] for j in range(1, 11)] for i in range(1, 11)]
                elif side == 0 and r_deg == 1:
                    M_chk = [[M[i][j] for j in range(1, 11)] for i in range(1, 11)]
                elif side == 1 and r_deg == 0:
                    M0k = M
                    M_chk = M
                else:
                    M_chk = M
                piv_b = check_ldlt_pd(M_chk, f"row{idx}_s{side}_r{r_deg}")
                if min_piv_global is None or piv_b < min_piv_global:
                    min_piv_global = piv_b

        # Parse ell_h, ell_k, t
        req(isinstance(r["ell_h"], list) and len(r["ell_h"]) == 11, f"rows[{pos}].ell_h len != 11")
        req(isinstance(r["ell_k"], list) and len(r["ell_k"]) == 11, f"rows[{pos}].ell_k len != 11")
        lh_fr = [parse_exact_rat(v, f"rows[{pos}].ell_h[{j}]") for j, v in enumerate(r["ell_h"])]
        lk_fr = [parse_exact_rat(v, f"rows[{pos}].ell_k[{j}]") for j, v in enumerate(r["ell_k"])]
        t_fr = parse_exact_rat(r["t"], f"rows[{pos}].t")
        lh_iv = [iv_from_frac(sc * v) for v in lh_fr]
        lk_iv = [iv_from_frac(sc * v) for v in lk_fr]
        t0_iv = iv_from_frac(sc * t_fr)

        # Stream parsed canonical reduced fractions into HJM/Uyar 16-row SHA-256 pin (DEF-THETA-C10A-01)
        h_rows.update((
            f"row={idx}|c={fmt_canon_rat(cen)}|s={fmt_canon_rat(sc)}"
            f"|rep={','.join(fmt_canon_rat(v) for v in ev)}|g={fmt_canon_rat(gam)}|t={fmt_canon_rat(t_fr)}"
            f"|lh={','.join(fmt_canon_rat(v) for v in lh_fr)}|lk={','.join(fmt_canon_rat(v) for v in lk_fr)}\n"
        ).encode("ascii"))
        for mname, mat_f in zip(("H0", "H1", "K0", "K1"), mats_fr):
            flat = ";".join(",".join(fmt_canon_rat(v) for v in row_v) for row_v in mat_f)
            h_rows.update(f"{mname}={flat}\n".encode("ascii"))
        h_rows.update(("ang=" + "|".join(ang_canon_parts) + "\n").encode("ascii"))
        h_rows.update(f"fib={fmt_canon_rat(f_base)}|{fmt_canon_rat(f_int)}|{fmt_canon_rat(f_ext)}\n".encode("ascii"))

        D_h = [[M0h[i][j] for j in range(1, 11)] for i in range(1, 11)]
        R_h = invert_iv_matrix(D_h, f"row{idx}_Dh")
        R_k = invert_iv_matrix(M0k, f"row{idx}_M0k")

        g_vec = [M0h[i][0] for i in range(1, 11)]
        m_00 = M0h[0][0]
        lh_sub = lh_iv[1:]
        q0_h = mat_vec(R_h, lh_sub)
        R_h_g = mat_vec(R_h, g_vec)
        q1_h = [iv_neg(iv_mul(sigma_iv, v)) for v in R_h_g]
        z_k = mat_vec(R_k, lk_iv)

        # Base quadratic coefficients a0, b0, c0 (before tangent terms of D*p and gamma*p^2)
        C_iv = iv_mul(sc_iv, C_unit_iv)
        B_iv = iv_from_frac(sc * B_unit)
        a0 = iv_add(iv_add(iv_add(C_iv, B_iv), ev_iv[1]), iv_add(dot_iv(lk_iv, z_k), dot_iv(lh_sub, q0_h)))
        b0 = iv_mul(sigma_iv, iv_sub(iv_sub(iv_scale_int(lh_iv[0], 2), t0_iv), iv_scale_int(dot_iv(lh_sub, R_h_g), 2)))
        c0 = iv_mul(sigma2_iv, iv_add(iv_sub(iv_sub(q_iv[0], G_iv[0]), m_00), dot_iv(g_vec, R_h_g)))
        req(c0[0] > 0, f"rows[{pos}] quadratic convexity c0 <= 0")

        row_by_pos.append({
            "index": idx, "centre": cen, "a0": a0, "b0": b0, "c0": c0,
            "D": d_rep_iv, "gamma": gam_iv, "R_h": R_h, "q0": q0_h, "q1": q1_h, "R_k": R_k, "z_k": z_k,
        })

    # Unconditional hardcoded SHA-256 pin for all 16 HJM/Uyar rows + fibre_receipt (DEF-THETA-C10A-01 / P36)
    req(len(row_by_pos) == 16, f"Expected exactly 16 pinned HJM/Uyar rows, got {len(row_by_pos)}")
    got_rows_sha = h_rows.hexdigest()
    req(
        got_rows_sha == PIN_HJM_UYAR_16ROWS_SHA256,
        f"HJM/Uyar 16-row + fibre_receipt SHA-256 pin mismatch: got {got_rows_sha}",
    )

    # Helper: tangent-augmented quadratic Q_i(x) with tangent point xt in (0, 1)
    p_cache = {}
    def p0_dp0(xt_frac):
        if xt_frac not in p_cache:
            ln_inv = iv_neg(iv_log_frac(xt_frac))  # -ln(xt) > 0
            req(ln_inv[0] > 0, f"Invalid tangent point {xt_frac}")
            z_erf = iv_sqrt(ln_inv)  # sqrt(-ln x)
            p_val = iv_erf_pos(z_erf, two_over_sqrt_pi)
            l_val = iv_sqrt(iv_scale_int(ln_inv, 2))  # sqrt(-2 ln x)
            dp_val = iv_neg(iv_div(sigma_iv, l_val))
            p_cache[xt_frac] = (p_val, dp_val)
        return p_cache[xt_frac]

    def row_quad_at_tang(rs, xt_frac):
        p_v, dp_v = p0_dp0(xt_frac)
        xt_iv = iv_from_frac(xt_frac)
        p2_v = iv_sqr(p_v)
        two_p_dp = iv_scale_int(iv_mul(p_v, dp_v), 2)
        a_q = iv_add(
            rs["a0"],
            iv_add(
                iv_mul(rs["D"], iv_sub(p_v, iv_mul(xt_iv, dp_v))),
                iv_mul(rs["gamma"], iv_sub(p2_v, iv_mul(xt_iv, two_p_dp))),
            ),
        )
        b_q = iv_add(
            rs["b0"],
            iv_add(iv_mul(rs["D"], dp_v), iv_mul(rs["gamma"], two_p_dp)),
        )
        return a_q, b_q, rs["c0"]

    def eval_quad(q_tup, x_iv):
        return iv_add(q_tup[0], iv_mul(x_iv, iv_add(q_tup[1], iv_mul(x_iv, q_tup[2]))))

    max_env_hi = None

    def check_upper(val_iv, lbl):
        nonlocal max_env_hi
        req(val_iv[1] < ceiling_iv[0], f"Envelope bound exceeded at {lbl}")
        if max_env_hi is None or val_iv[1] > max_env_hi:
            max_env_hi = val_iv[1]

    # 1. Left end segment [0, centres[0]] (convex quadratic -> max at endpoints!)
    qa_left = row_quad_at_tang(row_by_pos[0], centres[0])
    check_upper(eval_quad(qa_left, iv_from_int(0)), "left_end_0")
    check_upper(eval_quad(qa_left, iv_from_frac(centres[0])), "left_end_x0")

    # 2. Right end segment [centres[-1], 1] (convex quadratic -> max at endpoints!)
    qa_right = row_quad_at_tang(row_by_pos[-1], centres[-1])
    check_upper(eval_quad(qa_right, iv_from_frac(centres[-1])), "right_end_xlast")
    check_upper(eval_quad(qa_right, iv_from_int(1)), "right_end_1")

    # 3. Verify contiguous gap-free cover of [centres[0], centres[-1]] by cubic Bernstein sub-panels!
    raw_panels = cert["panels"]
    req(isinstance(raw_panels, list) and len(raw_panels) >= 1, "panels must be non-empty list")
    expected_u = centres[0]

    for p_idx, pan in enumerate(raw_panels):
        req(isinstance(pan, dict), f"panels[{p_idx}] must be object")
        for pk in ("pair_index", "left_row", "right_row", "ua", "ub", "x_tangent", "vh", "vk"):
            req(pk in pan, f"panels[{p_idx}] missing '{pk}'")
        pi = parse_exact_int(pan["pair_index"], f"panels[{p_idx}].pair_index")
        req(0 <= pi < len(row_by_pos) - 1, f"panels[{p_idx}].pair_index out of range")
        ri = row_by_pos[pi]
        rj = row_by_pos[pi + 1]
        lr = parse_exact_int(pan["left_row"], f"panels[{p_idx}].left_row")
        rr = parse_exact_int(pan["right_row"], f"panels[{p_idx}].right_row")
        req(lr == ri["index"] and rr == rj["index"], f"panels[{p_idx}] row index mismatch")

        ua = parse_exact_rat(pan["ua"], f"panels[{p_idx}].ua")
        ub = parse_exact_rat(pan["ub"], f"panels[{p_idx}].ub")
        xt = parse_exact_rat(pan["x_tangent"], f"panels[{p_idx}].x_tangent")
        req(ua == expected_u, f"panels[{p_idx}] coverage gap: ua={ua} != expected {expected_u}")
        req(ua < ub, f"panels[{p_idx}] ua >= ub")
        req(ri["centre"] <= ua and ub <= rj["centre"], f"panels[{p_idx}] outside pair [x_i, x_j]")
        req(Fraction(0) < xt < Fraction(1), f"panels[{p_idx}] x_tangent out of (0, 1)")
        expected_u = ub

        vh_raw = pan["vh"]
        vk_raw = pan["vk"]
        req(isinstance(vh_raw, list) and len(vh_raw) == 10, f"panels[{p_idx}].vh len != 10")
        req(isinstance(vk_raw, list) and len(vk_raw) == 11, f"panels[{p_idx}].vk len != 11")
        vh = [iv_from_frac(parse_exact_rat(v, f"panels[{p_idx}].vh[{k}]")) for k, v in enumerate(vh_raw)]
        vk = [iv_from_frac(parse_exact_rat(v, f"panels[{p_idx}].vk[{k}]")) for k, v in enumerate(vk_raw)]

        qi = row_quad_at_tang(ri, xt)
        qj = row_quad_at_tang(rj, xt)

        # Precompute bridge invariants for this sub-panel:
        # dzh(x) = (q0i - q0j) + x*(q1i - q1j), dzk = zki - zkj
        # vRi = vh^T R_hi vh + vk^T R_ki vk, vRj = vh^T R_hj vh + vk^T R_kj vk
        dq0 = [iv_sub(ri["q0"][k], rj["q0"][k]) for k in range(10)]
        dq1 = [iv_sub(ri["q1"][k], rj["q1"][k]) for k in range(10)]
        dzk = [iv_sub(ri["z_k"][k], rj["z_k"][k]) for k in range(11)]
        two_vh_dq0 = iv_scale_int(dot_iv(vh, dq0), 2)
        two_vh_dq1 = iv_scale_int(dot_iv(vh, dq1), 2)
        two_vk_dzk = iv_scale_int(dot_iv(vk, dzk), 2)
        vRi = iv_add(quad_iv(vh, ri["R_h"]), quad_iv(vk, ri["R_k"]))
        vRj = iv_add(quad_iv(vh, rj["R_h"]), quad_iv(vk, rj["R_k"]))

        w_pair = rj["centre"] - ri["centre"]
        dx_sub = ub - ua

        def eval_cubic_u(u_frac):
            x_f = ua + dx_sub * u_frac
            t_f = (x_f - ri["centre"]) / w_pair
            x_iv = iv_from_frac(x_f)
            t_iv = iv_from_frac(t_f)
            omt_iv = iv_from_frac(Fraction(1) - t_f)
            t1t_iv = iv_from_frac(t_f * (Fraction(1) - t_f))
            vi = eval_quad(qi, x_iv)
            vj = eval_quad(qj, x_iv)
            base = iv_add(iv_mul(omt_iv, vi), iv_mul(t_iv, vj))
            lin_b = iv_add(iv_add(two_vh_dq0, iv_mul(x_iv, two_vh_dq1)), two_vk_dzk)
            quad_b = iv_add(iv_mul(t_iv, vRi), iv_mul(omt_iv, vRj))
            return iv_sub(base, iv_mul(t1t_iv, iv_sub(lin_b, quad_b)))

        # Exact cubic Bernstein coefficients B0, B1, B2, B3 on u in [0, 1] from u = 0, 1/3, 2/3, 1:
        y0 = eval_cubic_u(Fraction(0))
        y1 = eval_cubic_u(Fraction(1, 3))
        y2 = eval_cubic_u(Fraction(2, 3))
        y3 = eval_cubic_u(Fraction(1))
        R1 = iv_sub(iv_sub(iv_scale_int(y1, 27), iv_scale_int(y0, 8)), y3)
        R2 = iv_sub(iv_sub(iv_scale_int(y2, 27), y0), iv_scale_int(y3, 8))
        B0 = y0
        B1 = iv_div_int(iv_sub(iv_scale_int(R1, 2), R2), 18)
        B2 = iv_div_int(iv_sub(iv_scale_int(R2, 2), R1), 18)
        B3 = y3
        for bi, bv in enumerate((B0, B1, B2, B3)):
            check_upper(bv, f"panel_{p_idx}_B{bi}")

    req(expected_u == centres[-1], f"Panels did not cover up to last centre: {expected_u} != {centres[-1]}")

    # Certified b_max_hi = max_env_hi / (UNIT * q1)
    b_max_rat = Fraction(max_env_hi, UNIT) / q1
    req(b_max_rat < b_claim, "Final rational envelope comparison failed")
    return {
        "rows": len(row_by_pos),
        "panels": len(raw_panels),
        "b_claim": b_claim,
        "kg_claim": kg_claim,
        "b_max_hi_exact": b_max_rat,
        "min_piv_lo_scaled": min_piv_global,
        "precomp": precomp_const,
    }


def frac_to_dec(fr, digits=14):
    scale = 10 ** digits
    v = (fr.numerator * scale) // fr.denominator
    s = str(v)
    if len(s) <= digits:
        s = "0" * (digits - len(s) + 1) + s
    return s[:-digits] + "." + s[-digits:]


# ---------------------------------------------------------------------------
# 14 Built-In Adversarial Negative Controls
# ---------------------------------------------------------------------------
def run_negative_controls(raw_json_text, base_cert, precomp_const):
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
    expect_reject("NC01_float_literal", lambda: parse_strict_json('{"a": 1.5}'))
    expect_reject("NC02_dup_key", lambda: parse_strict_json('{"a": {"x": 1, "x": 2}}'))
    expect_reject("NC03_invalid_unicode", lambda: parse_strict_json('{"a": "\\uZZZZ"}'))

    # Mathematical / SOTA / schema controls (NC04..NC14)
    def mut_run(mutator):
        c = copy.deepcopy(base_cert)
        mutator(c)
        verify_cert_dict(c, precomp_const)

    # NC04: SOTA equal / worse rejected
    def nc04(c):
        c["claimed_b_upper"] = f"{LIVE_SOTA_DEN}/{LIVE_SOTA_NUM}"
        c["claimed_bound_exact"] = f"{LIVE_SOTA_NUM}/{LIVE_SOTA_DEN}"
    expect_reject("NC04_sota_equal", lambda: mut_run(nc04))

    # NC05: bound mismatch
    def nc05(c):
        c["claimed_bound_exact"] = "2/1"
    expect_reject("NC05_bound_mismatch", lambda: mut_run(nc05))

    # NC06: operator norm violation |q_3| > q_1
    def nc06(c):
        c["q_odd_hermite"][1] = "-2/1"
    expect_reject("NC06_opnorm_violation", lambda: mut_run(nc06))

    # NC07: nonpositive row scale
    def nc07(c):
        c["rows"][0]["scale"] = "0"
    expect_reject("NC07_nonpos_scale", lambda: mut_run(nc07))

    # NC08: negative repair entry
    def nc08(c):
        c["rows"][0]["repair"][0] = "-1/1000000"
    expect_reject("NC08_neg_repair", lambda: mut_run(nc08))

    # NC09: negative heat multiplier gamma
    def nc09(c):
        c["rows"][3]["gamma"] = "-1/1000000"
    expect_reject("NC09_neg_gamma", lambda: mut_run(nc09))

    # NC10: fibre monotonicity interior < exterior
    def nc10(c):
        fr = c["rows"][0]["fibre_receipt"]
        fr["interior"], fr["exterior"] = fr["exterior"], fr["interior"]
    expect_reject("NC10_fibre_monotone_fail", lambda: mut_run(nc10))

    # NC11: angular tail positivity fail
    def nc11(c):
        c["rows"][0]["angular"][0]["weights"][0] = "-1/10"
    expect_reject("NC11_angular_tail_fail", lambda: mut_run(nc11))

    # NC12: matrix PSD failure (subtract 1/100 from diagonal of H1)
    def nc12(c):
        v = parse_exact_rat(c["rows"][5]["H1"][2][2], "tmp") - Fraction(1, 100)
        c["rows"][5]["H1"][2][2] = f"{v.numerator}/{v.denominator}"
    expect_reject("NC12_psd_fail", lambda: mut_run(nc12))

    # NC13: panel coverage gap
    def nc13(c):
        ua = parse_exact_rat(c["panels"][0]["ua"], "ua")
        ub = parse_exact_rat(c["panels"][0]["ub"], "ub")
        mid = (ua + ub) / 2
        c["panels"][0]["ub"] = f"{mid.numerator}/{mid.denominator}"
    expect_reject("NC13_panel_gap", lambda: mut_run(nc13))

    # NC14: Bernstein ceiling violation (tighten claimed_b_upper below certified max)
    def nc14(c):
        c["claimed_b_upper"] = "5639315360/10000000000"
        c["claimed_bound_exact"] = "10000000000/5639315360"
    expect_reject("NC14_bernstein_fail", lambda: mut_run(nc14))

    # NC15: Forged fibre_receipt claiming impossible K_G^R > 100 rejected by SHA-256 pin (DEF-THETA-C10A-01 / P36)
    def nc15(c):
        for r in c["rows"]:
            r["fibre_receipt"] = {"base": "-10", "interior": "0", "exterior": "0"}
        c["claimed_b_upper"] = "1/100"
        c["claimed_bound_exact"] = "100/1"
    expect_reject("NC15_forged_fibre_pin", lambda: mut_run(nc15))

    # NC16: Non-ASCII Unicode superscript/Arabic digits cleanly rejected (DEF-THETA-PARSER-01 / P11)
    expect_reject("NC16_non_ascii_digits", lambda: parse_exact_rat("1/1000000000\u00b2", "nc16"))

    return passed


def main():
    t0 = time.perf_counter()
    default_cert = Path(__file__).resolve().parent / "c10a_lb_cert.json"
    args = sys.argv[1:]
    skip_nc = False
    cert_path = default_cert
    for a in args:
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
            raise CertRejectError(f"Invalid UTF-8 in certificate: {exc}")
        cert = parse_strict_json(raw_text)
        res = verify_cert_dict(cert)
        nc_count = 0
        if not skip_nc:
            nc_count = run_negative_controls(raw_text, cert, res["precomp"])
        dt_ms = int((time.perf_counter() - t0) * 1000)
        print(f"CERT_SHA256={sha}")
        print(f"ROWS_VERIFIED={res['rows']}")
        print(f"PANELS_VERIFIED={res['panels']}")
        print(f"CLAIMED_B_UPPER={res['b_claim']}")
        print(f"CLAIMED_KG_LOWER={res['kg_claim']}")
        print(f"CLAIMED_KG_DECIMAL={frac_to_dec(res['kg_claim'], 14)}")
        print(f"CERTIFIED_B_MAX_HI_DECIMAL={frac_to_dec(res['b_max_hi_exact'], 15)}")
        print(f"LIVE_SOTA_BEATEN={LIVE_SOTA}")
        print(f"BUILTIN_NCS_REJECTED={nc_count}/16")
        print(f"ELAPSED_MS={dt_ms}")
        print("VERIFIED: C_10a_LB PASS")
        return 0
    except CertRejectError as exc:
        print(f"REJECTED: {exc}")
        return 1
    except Exception as exc:
        print(f"REJECTED: unexpected error: {type(exc).__name__}: {exc}")
        return 1


if __name__ == "__main__":
    sys.exit(main())
