#!/usr/bin/env python3
"""
Engine 1 Independent Zero-Float Pure-Stdlib Verifier for C_102c Upper Bound
(Packing Density of Congruent Regular Dodecahedra in R^3).

Verifies unconditionally:
    Delta_dod <= 974381575659 / 1000000000000 = 0.974381575659
strictly beating live teorth/optimizationproblems SOTA [NW2026-102c]
    0.974381684617
by -1.08958e-7 (and beating MIT [Xia2026b] 0.974382123 by -5.473e-7).

100% MIT provenance (xccElephant/dodecahedron-packing-bounds @ 8ee13e80,
dod_s28_s5_cert.json pinned by hardcoded canonical SHA-256) + our exact
Markov-Lukacs [u_min, +inf) radial SOS-SDP perturbation on W_0 preserving
all angular channels bit-for-bit identically.

Engineering guarantees:
  - Pure Python stdlib ONLY (0 third-party imports, 0 `math` import).
  - ZERO floats, ZERO float literals, ZERO ast.Assert, ZERO eval/exec.
  - Strict JSON loader rejecting duplicate keys at every depth, floats,
    scientific notation, NaN/Inf, lone UTF-16 surrogates, invalid \\u escapes,
    non-ASCII digits, raw int where string expected, and >512-bit integers.
  - Hardcoded canonical SHA-256 pin of MIT [Xia2026b] base matrices.
  - Independent exact rational Stein contractions, exact rational LDL^T on
    all 5 blocks (W0_new, W1, W5, Q0, Q1: 39/39 pivots > 0), exact polynomial
    SOS identity in Q[u], exact Q(sqrt(5)) volume check, and exact Machin pi
    lower bound.
  - 17 built-in adversarial negative controls.
"""

import copy
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path

F = Fraction
MAX_INT_BITS = 512
LIVE_SOTA = F(974381684617, 1000000000000)
PIN_XIA2026B_BASE_SHA256 = "0bd678c9e6095f94f9459fee61d067922a3f10a6770d34c5fbbd6eb15a2f2522"
EXPECTED_SA = F(7, 8)
EXPECTED_AL = F(49, 32)
EXPECTED_EPS = F(1, 500)
EXPECTED_R_MIN = F(501, 250)
EXPECTED_U_MIN = F(12299049, 4000000)
EXPECTED_SCALE_T = F(3, 1)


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
    req(v.bit_length() <= MAX_INT_BITS, f"{label}: exceeds {MAX_INT_BITS}-bit cap")
    return v


def parse_exact_int(val, label):
    req(isinstance(val, int) and not isinstance(val, bool), f"{label}: must be JSON integer")
    req(val.bit_length() <= MAX_INT_BITS, f"{label}: exceeds {MAX_INT_BITS}-bit cap")
    return val


def parse_exact_rat(val, label):
    req(isinstance(val, str), f"{label}: must be rational string")
    s = val.strip()
    req(len(s) > 0, f"{label}: empty rational string")
    for bad in (".", "e", "E", " ", "\t", "\n", "\r", "+"):
        req(bad not in s, f"{label}: forbidden char '{bad}'")
    if "/" in s:
        parts = s.split("/")
        req(len(parts) == 2, f"{label}: malformed fraction")
        num = parse_int_str(parts[0], label + ".num")
        den = parse_int_str(parts[1], label + ".den")
        req(den > 0, f"{label}: denominator must be > 0")
        return F(num, den)
    return F(parse_int_str(s, label), 1)


def frac_to_dec_ceil(q, digits):
    scale = 10 ** digits
    n = q.numerator * scale
    d = q.denominator
    c = (n + d - 1) // d if n >= 0 else -((-n) // d)
    neg = c < 0
    if neg:
        c = -c
    whole, frac = divmod(c, scale)
    sign = "-" if neg else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


def frac_to_dec_floor(q, digits):
    scale = 10 ** digits
    v = (q.numerator * scale) // q.denominator
    neg = v < 0
    if neg:
        v = -v
    whole, frac = divmod(v, scale)
    sign = "-" if neg else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


# ---------------------------------------------------------------------------
# Pure-Integer Combinatorics, Machin Pi, Exact Rational LDL^T & Stein Algebra
# ---------------------------------------------------------------------------
def fact_exact(n):
    r = 1
    for k in range(2, n + 1):
        r *= k
    return r


def comb_exact(n, k):
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - k + i
        den *= i
    return num // den


def double_fact(n):
    r = 1
    while n > 1:
        r *= n
        n -= 2
    return r


def machin_pi_lo():
    """Exact certified lower bound on pi via Machin's formula 16*atan(1/5) - 4*atan(1/239)."""
    def atan_bounds(m, terms):
        acc = F(0, 1)
        m2 = m * m
        pm = m
        for k in range(terms):
            t = F(1, (2 * k + 1) * pm)
            acc = acc + t if (k & 1) == 0 else acc - t
            pm *= m2
        nxt = F(1, (2 * terms + 1) * pm)
        if (terms & 1) == 0:
            return acc, acc + nxt
        return acc - nxt, acc

    a5_lo, _ = atan_bounds(5, 22)
    _, a239_hi = atan_bounds(239, 10)
    return 16 * a5_lo - 4 * a239_hi


def add_d(d, k, v):
    if v == 0:
        return
    nv = d.get(k, F(0, 1)) + v
    if nv == 0:
        d.pop(k, None)
    else:
        d[k] = nv


def exact_rational_ldlt(M, label):
    n = len(M)
    req(n >= 1, f"{label}: empty matrix")
    for i in range(n):
        req(len(M[i]) == n, f"{label}: non-square matrix")
        for j in range(i + 1, n):
            req(M[i][j] == M[j][i], f"{label}: matrix not symmetric at ({i},{j})")
    L = [[F(1 if i == j else 0, 1) for j in range(n)] for i in range(n)]
    D = [F(0, 1)] * n
    for j in range(n):
        s = M[j][j]
        for k in range(j):
            s -= L[j][k] * L[j][k] * D[k]
        req(s > 0, f"{label}: non-positive LDL^T pivot at index {j}")
        D[j] = s
        for i in range(j + 1, n):
            acc = M[i][j]
            for k in range(j):
                acc -= L[i][k] * L[j][k] * D[k]
            L[i][j] = acc / D[j]
    # Exact algebraic reconstruction check L D L^T == M
    for i in range(n):
        for j in range(n):
            rec = F(0, 1)
            for k in range(n):
                rec += L[i][k] * D[k] * L[j][k]
            req(rec == M[i][j], f"{label}: LDL^T reconstruction mismatch at ({i},{j})")
    return D


def poly1d_F(m):
    return {m - 2 * k: F(comb_exact(m, 2 * k) * double_fact(2 * k - 1), 1 << k) for k in range(m // 2 + 1)}


def poly1d_deriv(P, d):
    cur = dict(P)
    for _ in range(d):
        cur = {p - 1: v * F(p, 1) for p, v in cur.items() if p > 0}
    return cur


def stein_reduce(init_st):
    st = dict(init_st)
    while True:
        nxt = {}
        ch = False
        for (ks, p, q, d, atu, bt2, mm, nn), v in st.items():
            if atu > 0:
                ch = True
                if atu >= 2:
                    add_d(nxt, (ks + 1, p, q, d, atu - 2, bt2, mm, nn), F(atu - 1, 2) * v)
                if bt2 >= 1:
                    add_d(nxt, (ks, p, q, d, atu, bt2 - 1, mm, nn), F(bt2, 1) * v)
                if mm >= 1:
                    add_d(nxt, (ks, p + 1, q, d, atu - 1, bt2, mm - 1, nn), F(mm, 2) * v)
                if nn >= 1:
                    add_d(nxt, (ks, p, q + 1, d, atu - 1, bt2, mm, nn - 1), F(-nn, 2) * v)
            elif bt2 > 0:
                ch = True
                add_d(nxt, (ks, p, q, d, 0, bt2 - 1, mm, nn), F(3 + 2 * (bt2 - 1) + mm + nn, 2) * v)
                if mm >= 1:
                    add_d(nxt, (ks, p + 1, q, d, 0, bt2 - 1, mm - 1, nn), F(-mm, 2) * v)
                if nn >= 1:
                    add_d(nxt, (ks, p, q + 1, d, 0, bt2 - 1, mm, nn - 1), F(-nn, 2) * v)
            else:
                add_d(nxt, (ks, p, q, d, 0, 0, mm, nn), v)
        st = nxt
        if not ch:
            break
    out = {}
    for (ks, p0, q0, d0, _, _, mm, nn), v in st.items():
        Fm = poly1d_F(mm)
        Fn = poly1d_F(nn)
        mmin = mm if mm < nn else nn
        for dd in range(mmin + 1):
            fac = F(1, (1 << dd) * fact_exact(dd))
            for pm, vpm in poly1d_deriv(Fm, dd).items():
                for qn, vqn in poly1d_deriv(Fn, dd).items():
                    add_d(out, (ks, p0 + pm, q0 + qn, d0 + dd), v * fac * vpm * vqn)
    return out


def mul_r2_factors(st, a_pow, b_pow):
    for _ in range(a_pow):
        nxt = {}
        for (ks, p, q, d, atu, bt2, mm, nn), v in st.items():
            add_d(nxt, (ks + 1, p, q, d, atu, bt2, mm, nn), v)
            add_d(nxt, (ks, p, q, d, atu + 1, bt2, mm, nn), F(2, 1) * v)
            add_d(nxt, (ks, p, q, d, atu, bt2 + 1, mm, nn), v)
        st = nxt
    for _ in range(b_pow):
        nxt = {}
        for (ks, p, q, d, atu, bt2, mm, nn), v in st.items():
            add_d(nxt, (ks + 1, p, q, d, atu, bt2, mm, nn), v)
            add_d(nxt, (ks, p, q, d, atu + 1, bt2, mm, nn), F(-2, 1) * v)
            add_d(nxt, (ks, p, q, d, atu, bt2 + 1, mm, nn), v)
        st = nxt
    return st


def contract_ih_s0(a1, m1, a2, m2):
    red = stein_reduce(mul_r2_factors({(0, 0, 0, 0, 0, 0, m1, m2): F(1, 1)}, a1, a2))
    fac = (F(1, 6) if m1 == 0 else F(1, 1)) * (F(1, 6) if m2 == 0 else F(1, 1))
    return {k: v * fac for k, v in red.items()}


def contract_ih_s1(sp1, sp2):
    t1, a1, m1 = sp1
    t2, a2, m2 = sp2
    if t1 == "g" and t2 == "g":
        st = {(0, 0, 0, 1, 0, 0, m1, m2): F(1, 1)}
    elif t1 == "eg1" and t2 == "eg1":
        st = {(0, 0, 0, 0, 0, 1, m1, m2): F(1, 1), (1, 0, 0, 0, 0, 0, m1, m2): F(-1, 1)}
    elif t1 == "eg1" and t2 == "g":
        st = {(0, 0, 0, 0, 0, 0, m1, m2 + 1): F(1, 1), (0, 0, 1, 0, 0, 0, m1, m2): F(-2, 1)}
    else:
        st = {(0, 0, 0, 0, 0, 0, m1 + 1, m2): F(1, 1), (0, 1, 0, 0, 0, 0, m1, m2): F(-2, 1)}
    return stein_reduce(mul_r2_factors(st, a1, a2))


def contract_s5_rad_exact(a1, a2):
    st = {}
    add_d(st, (0, 0, 0, 5, 0, 0, 1, 1), F(175, 64))
    add_d(st, (0, 0, 0, 0, 0, 1, 0, 0), F(-75, 16) / F(36, 1))
    add_d(st, (1, 0, 0, 0, 0, 0, 0, 0), F(75, 16) / F(36, 1))
    return stein_reduce(mul_r2_factors(st, a1, a2))


def eval_gram_from_stein(Tdict):
    acc = F(0, 1)
    for (ks, p, q, d), c in Tdict.items():
        if ks == 0 and p == 0 and q == 0:
            req((d & 1) == 0, "Odd d in Gram evaluation")
            acc += c * (F(36, 1) if d == 0 else (F(6, 1) + F(30, 5 ** (d // 2))))
    return acc


def eval_v0_exact(a, m):
    acc = F(0, 1)
    fa = fact_exact(a)
    for i in range(a + 1):
        for j in range(a + 1 - i):
            k = a - i - j
            mc = fa // (fact_exact(i) * fact_exact(j) * fact_exact(k))
            acc += F(mc * double_fact(2 * i + m - 1) * double_fact(2 * j - 1) * double_fact(2 * k - 1), 1)
    return acc * (F(1, 1) if m == 0 else F(6, 1))


def fold_ih_entry(Tdict):
    out = {}

    def expand_single(p):
        if p == 0:
            return [("1", 0, F(6, 1))]
        if p == 2:
            return [("1", 1, F(2, 1))]
        if p == 4:
            return [("1", 2, F(6, 5))]
        if p == 6:
            return [("I6", 0, F(1, 1))]
        if p == 8:
            return [("I6", 1, F(28, 15)), ("1", 4, F(-14, 15))]
        if p == 10:
            return [("I10", 0, F(1, 1))]
        raise CertRejectError(f"Unexpected harmonic power p={p}")

    def add_single(p, ks, c):
        for tp, es, cc in expand_single(p):
            v = c * cc
            if tp == "1":
                add_d(out, ("RAD", ks + es), v)
            elif tp == "I6":
                add_d(out, ("AI6", ks + es + 3), F(1, 2) * v)
            elif tp == "I10":
                add_d(out, ("BI10", ks + es + 5), F(1, 2) * v)

    for (ks, p, q, d), c in Tdict.items():
        if c == 0:
            continue
        if d == 0:
            for tu, esu, cu in expand_single(p):
                for tv, esv, cv in expand_single(q):
                    v = c * cu * cv
                    kt = ks + esu + esv
                    if tu == "1" and tv == "1":
                        add_d(out, ("RAD", kt), v)
                    elif (tu, tv) in (("1", "I6"), ("I6", "1")):
                        add_d(out, ("AI6", kt + 3), F(1, 2) * v)
                    elif (tu, tv) in (("1", "I10"), ("I10", "1")):
                        add_d(out, ("BI10", kt + 5), F(1, 2) * v)
                    elif tu == "I6" and tv == "I6":
                        add_d(out, ("P66", kt + 6), v)
                    elif (tu, tv) in (("I6", "I10"), ("I10", "I6")):
                        add_d(out, ("P610", kt + 8), F(1, 2) * v)
                    elif tu == "I10" and tv == "I10":
                        add_d(out, ("P1010", kt + 10), v)
        elif d == 1 and (p == 1 or q == 1):
            if p == 1 and q == 1:
                add_d(out, ("RAD", ks + 1), F(-4, 1) * c)
            elif p == 1:
                add_single(q + 1, ks, F(-2, 1) * c)
            else:
                add_single(p + 1, ks, F(-2, 1) * c)
        elif d == 2 and (p == 0 or q == 0):
            if p == 0 and q == 0:
                add_d(out, ("RAD", ks), F(12, 1) * c)
            elif p == 0:
                add_single(q, ks, F(2, 1) * c)
            else:
                add_single(p, ks, F(2, 1) * c)
        elif d == 4 and (p == 0 or q == 0):
            if p == 0 and q == 0:
                add_d(out, ("RAD", ks), F(36, 5) * c)
            elif p == 0:
                add_single(q, ks, F(6, 5) * c)
            else:
                add_single(p, ks, F(6, 5) * c)
        else:
            a = p if p < q else q
            b = q if p < q else p
            add_d(out, (("S", a, b, d), ks + (p + q) // 2), c if a == b else F(1, 2) * c)
    return out


def poly_mul_Q(a, b):
    out = [F(0, 1)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def parse_int_matrix_str(raw, rows, cols, label):
    req(isinstance(raw, list) and len(raw) == rows, f"{label}: expected {rows} rows")
    out = []
    for i, row in enumerate(raw):
        req(isinstance(row, list) and len(row) == cols, f"{label}[{i}]: expected {cols} cols")
        out.append([parse_int_str(v, f"{label}[{i}][{j}]") for j, v in enumerate(row)])
    return out


def parse_rat_matrix_str(raw, rows, cols, label):
    req(isinstance(raw, list) and len(raw) == rows, f"{label}: expected {rows} rows")
    out = []
    for i, row in enumerate(raw):
        req(isinstance(row, list) and len(row) == cols, f"{label}[{i}]: expected {cols} cols")
        out.append([parse_exact_rat(v, f"{label}[{i}][{j}]") for j, v in enumerate(row)])
    return out


def build_base_pin(den, s0, s1, s5, w0, w1, w5):
    lines = [f"XIA2026B_DOD_S28_S5_V1:DEN={den}\n"]
    lines.append("S0:" + ";".join(f"{a},{m}" for a, m in s0) + "\n")
    lines.append("S1:" + ";".join(f"{t},{a},{m}" for t, a, m in s1) + "\n")
    lines.append("S5:" + ",".join(str(a) for a in s5) + "\n")
    for tag, M in (("W0", w0), ("W1", w1), ("W5", w5)):
        for row in M:
            lines.append(tag + ":" + ",".join(str(x) for x in row) + "\n")
    return hashlib.sha256("".join(lines).encode("ascii")).hexdigest()


def verify_cert_dict(cert, precomp=None):
    req(isinstance(cert, dict), "Certificate root must be object")
    req(cert.get("schema_version") == "c102c_dodecahedron_ub_v1", "Unexpected schema_version")
    req(cert.get("constant_id") == "102c", "Unexpected constant_id")
    req(cert.get("side") == "upper_bound", "Unexpected side")

    prov = cert.get("provenance")
    req(isinstance(prov, dict), "provenance must be object")
    req(prov.get("upstream_base_matrices_pin_sha256") == PIN_XIA2026B_BASE_SHA256, "provenance pin mismatch")

    geom = cert.get("geometry")
    req(isinstance(geom, dict), "geometry must be object")
    sa_Q = parse_exact_rat(geom.get("sa"), "geometry.sa")
    al_Q = parse_exact_rat(geom.get("al"), "geometry.al")
    eps_Q = parse_exact_rat(geom.get("eps_cert"), "geometry.eps_cert")
    r_min_Q = parse_exact_rat(geom.get("r_min"), "geometry.r_min")
    u_min_Q = parse_exact_rat(geom.get("u_min"), "geometry.u_min")
    scale_t_Q = parse_exact_rat(geom.get("sos_shift_scale"), "geometry.sos_shift_scale")
    V_hi_Q = parse_exact_rat(geom.get("V_hi_Q"), "geometry.V_hi_Q")
    pi32_lo_Q = parse_exact_rat(geom.get("pi32_lo_Q"), "geometry.pi32_lo_Q")

    req(sa_Q == EXPECTED_SA and al_Q == EXPECTED_AL and eps_Q == EXPECTED_EPS, "Geometry sa/al/eps mismatch")
    req(r_min_Q == F(2, 1) * (1 + eps_Q) and r_min_Q == EXPECTED_R_MIN, "r_min mismatch")
    req(u_min_Q == (sa_Q * sa_Q) * (r_min_Q * r_min_Q) and u_min_Q == EXPECTED_U_MIN, "u_min mismatch")
    req(scale_t_Q == EXPECTED_SCALE_T, "sos_shift_scale mismatch")

    # Exact Q(sqrt(5)) volume upper bound check: V_dod = sqrt(13000 - 5800*sqrt(5)) <= V_hi_Q
    diff_v = F(13000, 1) - V_hi_Q * V_hi_Q
    req(V_hi_Q > 0 and diff_v > 0 and (5 * 5800 * 5800 > diff_v * diff_v), "V_hi_Q does not upper-bound V_dod")

    # Exact Machin pi^(3/2) lower bound check
    pi_lo = machin_pi_lo()
    req(pi32_lo_Q > 0 and pi32_lo_Q * pi32_lo_Q < pi_lo * pi_lo * pi_lo, "pi32_lo_Q does not lower-bound pi^(3/2)")

    # 1. Parse and pin immutable MIT [Xia2026b] base matrices FIRST
    DEN = parse_int_str(cert.get("base_den"), "base_den")
    req(DEN > 0, "base_den must be > 0")

    s0_raw = cert.get("S0_sp")
    req(isinstance(s0_raw, list) and len(s0_raw) == 9, "S0_sp must have length 9")
    S0_sp = []
    for i, item in enumerate(s0_raw):
        req(isinstance(item, list) and len(item) == 2, f"S0_sp[{i}] invalid")
        S0_sp.append((parse_exact_int(item[0], f"S0_sp[{i}][0]"), parse_exact_int(item[1], f"S0_sp[{i}][1]")))

    s1_raw = cert.get("S1_sp")
    req(isinstance(s1_raw, list) and len(s1_raw) == 13, "S1_sp must have length 13")
    S1_sp = []
    for i, item in enumerate(s1_raw):
        req(isinstance(item, list) and len(item) == 3, f"S1_sp[{i}] invalid")
        req(item[0] in ("g", "eg1"), f"S1_sp[{i}][0] invalid tag")
        S1_sp.append((item[0], parse_exact_int(item[1], f"S1_sp[{i}][1]"), parse_exact_int(item[2], f"S1_sp[{i}][2]")))

    s5_raw = cert.get("S5_sp")
    req(isinstance(s5_raw, list) and len(s5_raw) == 6, "S5_sp must have length 6")
    S5_sp = [parse_exact_int(v, f"S5_sp[{i}]") for i, v in enumerate(s5_raw)]

    W0_base_int = parse_int_matrix_str(cert.get("W0_base_int"), 9, 9, "W0_base_int")
    W1_int = parse_int_matrix_str(cert.get("W1_int"), 13, 13, "W1_int")
    W5_int = parse_int_matrix_str(cert.get("W5_int"), 6, 6, "W5_int")

    base_pin = build_base_pin(DEN, S0_sp, S1_sp, S5_sp, W0_base_int, W1_int, W5_int)
    req(base_pin == PIN_XIA2026B_BASE_SHA256, f"MIT [Xia2026b] base matrices SHA-256 pin mismatch: {base_pin}")

    # Verify radial sub-block indices 0..5 are purely radial (m=0)
    for i in range(6):
        req(S0_sp[i] == (i, 0), f"S0_sp[{i}] must be ({i}, 0)")

    # 2. Parse perturbation dW_RR_Q and SOS Gram matrices Q0, Q1
    dW_RR_Q = parse_rat_matrix_str(cert.get("dW_RR_Q"), 6, 6, "dW_RR_Q")
    for i in range(6):
        for j in range(i + 1, 6):
            req(dW_RR_Q[i][j] == dW_RR_Q[j][i], f"dW_RR_Q not symmetric at ({i},{j})")

    Q0_den = parse_int_str(cert.get("Q0_den"), "Q0_den")
    Q1_den = parse_int_str(cert.get("Q1_den"), "Q1_den")
    req(Q0_den > 0 and Q1_den > 0, "Q0_den/Q1_den must be > 0")
    Q0_int = parse_int_matrix_str(cert.get("Q0_int"), 6, 6, "Q0_int")
    Q1_int = parse_int_matrix_str(cert.get("Q1_int"), 5, 5, "Q1_int")
    Q0_Q = [[F(Q0_int[i][j], Q0_den) for j in range(6)] for i in range(6)]
    Q1_Q = [[F(Q1_int[i][j], Q1_den) for j in range(5)] for i in range(5)]

    W0_base_Q = [[F(W0_base_int[i][j], DEN) for j in range(9)] for i in range(9)]
    W1_Q = [[F(W1_int[i][j], DEN) for j in range(13)] for i in range(13)]
    W5_Q = [[F(W5_int[i][j], DEN) for j in range(6)] for i in range(6)]
    W0_new_Q = [
        [W0_base_Q[i][j] + (dW_RR_Q[i][j] if (i < 6 and j < 6) else F(0, 1)) for j in range(9)]
        for i in range(9)
    ]

    # 3. Exact rational LDL^T on ALL 5 SPD blocks (39 pivots > 0!)
    D_w0 = exact_rational_ldlt(W0_new_Q, "W0_new")
    D_w1 = exact_rational_ldlt(W1_Q, "W1")
    D_w5 = exact_rational_ldlt(W5_Q, "W5")
    D_q0 = exact_rational_ldlt(Q0_Q, "Q0_sos")
    D_q1 = exact_rational_ldlt(Q1_Q, "Q1_sos")

    # 4. Independent exact rational Stein contractions (can reuse immutable precomputed tables in NCs)
    if precomp is None:
        T0_Q = [[contract_ih_s0(S0_sp[i][0], S0_sp[i][1], S0_sp[j][0], S0_sp[j][1]) for j in range(9)] for i in range(9)]
        T1_Q = [[contract_ih_s1(S1_sp[i], S1_sp[j]) for j in range(13)] for i in range(13)]
        T5_Q = [[contract_s5_rad_exact(S5_sp[i], S5_sp[j]) for j in range(6)] for i in range(6)]
        G0_Q = [[eval_gram_from_stein(T0_Q[i][j]) for j in range(9)] for i in range(9)]
        G1_Q = [[eval_gram_from_stein(T1_Q[i][j]) for j in range(13)] for i in range(13)]
        G5_Q = [[eval_gram_from_stein(T5_Q[i][j]) for j in range(6)] for i in range(6)]
        v0_Q = [eval_v0_exact(a, m) for a, m in S0_sp]
        F0_RR = [[fold_ih_entry(T0_Q[i][j]) for j in range(6)] for i in range(6)]
        precomp = (G0_Q, G1_Q, G5_Q, v0_Q, F0_RR)
    else:
        G0_Q, G1_Q, G5_Q, v0_Q, F0_RR = precomp

    # 5. Exact Markov-Lukacs SOS polynomial identity in Q[u] and zero angular leak!
    folded_delta = {}
    for i in range(6):
        for j in range(6):
            w = dW_RR_Q[i][j]
            if w != 0:
                for k, v in F0_RR[i][j].items():
                    add_d(folded_delta, k, w * v)

    for k in folded_delta:
        req(isinstance(k, tuple) and len(k) == 2 and k[0] == "RAD", f"Non-radial leak in perturbation: {k}")

    # Build SOS polynomial S(u) = b0(t)^T Q0 b0(t) + (u - u_min) b1(t)^T Q1 b1(t) in Q[u]
    T_pow_Q = [[F(1, 1)]]
    lin_t_Q = [-u_min_Q / scale_t_Q, F(1, 1) / scale_t_Q]
    for _ in range(5):
        T_pow_Q.append(poly_mul_Q(T_pow_Q[-1], lin_t_Q))
    lin_u_Q = [-u_min_Q, F(1, 1)]

    sos_u = [F(0, 1)] * 11
    for a in range(6):
        for b in range(6):
            qab = Q0_Q[a][b]
            if qab != 0:
                p = poly_mul_Q(T_pow_Q[a], T_pow_Q[b])
                for k, val in enumerate(p):
                    sos_u[k] += qab * val
    for a in range(5):
        for b in range(5):
            qab = Q1_Q[a][b]
            if qab != 0:
                p = poly_mul_Q(poly_mul_Q(T_pow_Q[a], T_pow_Q[b]), lin_u_Q)
                for k, val in enumerate(p):
                    sos_u[k] += qab * val

    for k in range(11):
        p_delta_k = folded_delta.get(("RAD", k), F(0, 1))
        req(p_delta_k + sos_u[k] == 0, f"Exact SOS polynomial identity failed at u^{k}")
    for (tag, k), val in folded_delta.items():
        req(0 <= k <= 10, f"Unexpected radial degree u^{k}")

    # 6. Exact rational packing density upper bound and strict live SOTA gate
    f0_num_Q = F(0, 1)
    for i in range(9):
        for j in range(9):
            f0_num_Q += W0_new_Q[i][j] * G0_Q[i][j]
    for i in range(13):
        for j in range(13):
            f0_num_Q += W1_Q[i][j] * G1_Q[i][j]
    for i in range(6):
        for j in range(6):
            f0_num_Q += W5_Q[i][j] * G5_Q[i][j]

    lam_den_Q = F(0, 1)
    for i in range(9):
        for j in range(9):
            lam_den_Q += v0_Q[i] * W0_new_Q[i][j] * v0_Q[j]
    req(f0_num_Q > 0 and lam_den_Q > 0, "f0_num and lam_den must be > 0")

    raw_hi_Q = V_hi_Q * (sa_Q ** 3) * f0_num_Q / (lam_den_Q * pi32_lo_Q)
    eff_hi_Q = raw_hi_Q * ((1 + eps_Q) ** 3)

    claimed_ub = parse_exact_rat(cert.get("claimed_eff_ub"), "claimed_eff_ub")
    req(eff_hi_Q <= claimed_ub, "Overclaimed bound: exact eff_hi_Q > claimed_eff_ub")
    req(claimed_ub < LIVE_SOTA, "claimed_eff_ub does not strictly beat live SOTA [NW2026-102c]")

    return {
        "pivots_total": len(D_w0) + len(D_w1) + len(D_w5) + len(D_q0) + len(D_q1),
        "raw_hi_Q": raw_hi_Q,
        "eff_hi_Q": eff_hi_Q,
        "claimed_ub": claimed_ub,
        "gain": LIVE_SOTA - claimed_ub,
        "precomp": precomp,
    }


def run_negative_controls(valid_cert, precomp):
    passed = 0

    def expect_reject(name, fn):
        nonlocal passed
        try:
            fn()
        except CertRejectError:
            passed += 1
            return
        raise CertRejectError(f"Negative control {name} FAILED (was unexpectedly accepted)")

    def mut(fn):
        c = copy.deepcopy(valid_cert)
        fn(c)
        verify_cert_dict(c, precomp=precomp)

    expect_reject("NC01_dup_key_top", lambda: parse_strict_json('{"a": 1, "a": 2}'))
    expect_reject("NC02_dup_key_nested", lambda: parse_strict_json('{"g": {"sa": "7/8", "sa": "7/8"}}'))
    expect_reject("NC03_json_float", lambda: parse_strict_json('{"x": 0.974}'))
    expect_reject("NC04_json_sci", lambda: parse_strict_json('{"x": 1e-7}'))
    expect_reject("NC05_json_nan", lambda: parse_strict_json('{"x": NaN}'))
    expect_reject("NC06_lone_surrogate", lambda: parse_strict_json('{"s": "\\uD800"}'))
    expect_reject("NC07_unicode_digits", lambda: parse_int_str("\u0669\u0667\u0664", "nc07"))
    expect_reject("NC08_raw_int_str", lambda: mut(lambda c: c.__setitem__("Q0_den", 1000)))
    expect_reject("NC09_bit_cap", lambda: parse_int_str("9" * 200, "nc09"))
    # NC10: Tampered MIT [Xia2026b] base matrix entry -> SHA-256 pin rejects!
    expect_reject("NC10_base_pin_tamper", lambda: mut(lambda c: c["W0_base_int"][0].__setitem__(0, "1")))
    # NC11: Non-PSD Q0 SOS Gram matrix (negate diagonal)
    expect_reject("NC11_non_psd_Q0", lambda: mut(lambda c: c["Q0_int"][0].__setitem__(0, "-1")))
    # NC12: Non-PSD Q1 SOS Gram matrix (negate diagonal)
    expect_reject("NC12_non_psd_Q1", lambda: mut(lambda c: c["Q1_int"][0].__setitem__(0, "-1")))
    # NC13: Broken SOS polynomial identity (perturb Q0[0][0] by +1 without changing dW_RR)
    def nc13(c):
        v = parse_int_str(c["Q0_int"][0][0], "q00")
        c["Q0_int"][0][0] = str(v + 1)
    expect_reject("NC13_sos_poly_mismatch", lambda: mut(nc13))
    # NC14: Non-PSD W0_new (subtract huge diagonal from dW_RR_Q[0][0])
    expect_reject("NC14_non_psd_W0_new", lambda: mut(lambda c: c["dW_RR_Q"][0].__setitem__(0, "-100/1")))
    # NC15: Overclaimed bound (subtract 1e-12 from claimed_eff_ub)
    def nc15(c):
        cl = parse_exact_rat(c["claimed_eff_ub"], "cl")
        c["claimed_eff_ub"] = f"{cl.numerator - 1}/{cl.denominator}"
    expect_reject("NC15_overclaimed_bound", lambda: mut(nc15))
    # NC16: Claim equal to live SOTA [NW2026-102c] (strict inequality gate!)
    expect_reject("NC16_live_sota_equality", lambda: mut(lambda c: c.__setitem__("claimed_eff_ub", "974381684617/1000000000000")))
    # NC17: Forged V_hi_Q below exact V_dod
    expect_reject("NC17_forged_volume", lambda: mut(lambda c: c["geometry"].__setitem__("V_hi_Q", "555/100")))

    return passed


def main():
    default_cert = Path(__file__).resolve().parent / "c102c_ub_cert.json"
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
        nc_count = 0 if skip_nc else run_negative_controls(cert, res["precomp"])
        print(f"CERT_SHA256={sha}")
        print(f"BASE_PIN_SHA256={PIN_XIA2026B_BASE_SHA256}")
        print(f"LDLT_STRICT_PD_PIVOTS={res['pivots_total']}/39")
        print(f"U_MIN_EXACT={EXPECTED_U_MIN}")
        print(f"SOS_IDENTITY_DEGREE=10")
        print(f"ANGULAR_LEAK_TERMS=0")
        print(f"RAW_UB_CEIL12={frac_to_dec_ceil(res['raw_hi_Q'], 12)}")
        print(f"EFF_UB_CEIL12={frac_to_dec_ceil(res['eff_hi_Q'], 12)}")
        print(f"CLAIMED_EFF_UB={res['claimed_ub']}")
        print(f"LIVE_SOTA_BEATEN={LIVE_SOTA}")
        print(f"IMPROVEMENT_DEC12={frac_to_dec_floor(res['gain'], 12)}")
        print(f"BUILTIN_NCS_REJECTED={nc_count}/17")
        print("VERIFIED: C_102c_UB PASS")
        return 0
    except CertRejectError as exc:
        print(f"REJECTED: {exc}")
        return 1
    except Exception as exc:
        print(f"REJECTED: unexpected error: {type(exc).__name__}: {exc}")
        return 1


if __name__ == "__main__":
    sys.exit(main())
