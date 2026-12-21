# Pure Stdlib Python Engine 1 Independent Verifier for WR #87 (C_36a UB — Sphere Packing in R^4)
# Zero third-party imports, zero floats, zero assert, zero eval/exec/compile/pickle.
# Strict RFC-8259 zero-float JSON parser, strict top-level key whitelist, canonical SOTA SHA-256 pin,
# exact Q LDL^T strict PD, exact Z pseudo-remainder Sturm sequences on [0, inf) & [rho1, inf),
# exact 80-bit pure-integer 1D centered B&B (Layer 3) & 3D Degree-3 Taylor Model (TM3) B&B
# (Layer 4 All-Short Cyclic & Layer 5 Boundary-Conforming Far), 22 built-in negative controls.

import hashlib
import math
import sys
from fractions import Fraction
from pathlib import Path

EXPECTED_SCHEMA = "wr87_c36a_ub_v1"
EXPECTED_SOTA_SHA256 = "65b432836e91660d65a978d4101678b33164c9de551158c6a7422699f9220357"
BITS = 80
ONE = 1 << BITS
MASK = ONE - 1

EXPECTED_TOP_KEYS = {
    "A_blocks_num",
    "D2",
    "L",
    "R_ratio_exact",
    "R_s_exact",
    "beta_exact",
    "c_laguerre_num",
    "claimed_bound_exact",
    "coeff_den_bits",
    "constant_id",
    "dimension",
    "direction",
    "interval_bits",
    "m_radial",
    "r_s_exact",
    "rho0_exact",
    "rho1_exact",
    "schema_version",
    "sota_reference",
    "sota_reference_sha256",
    "tier_classification",
    "unconditional",
    "wr_id",
}


class VerificationError(Exception):
    pass


def fail(msg):
    raise VerificationError(msg)


def sha256_hex(data):
    return hashlib.sha256(data).hexdigest()


# ---------------- Strict RFC-8259 Zero-Float JSON Parser ----------------

def parse_strict_json(raw_bytes):
    try:
        s = raw_bytes.decode("utf-8")
    except UnicodeDecodeError:
        fail("invalid UTF-8")
    n = len(s)
    pos = 0

    def skip_ws():
        nonlocal pos
        while pos < n and s[pos] in " \t\r\n":
            pos += 1

    def parse_str():
        nonlocal pos
        if pos >= n or s[pos] != '"':
            fail("expected string")
        pos += 1
        out = []
        while pos < n:
            idx_q = s.find('"', pos)
            idx_b = s.find("\\", pos)
            if idx_q == -1:
                fail("unterminated string")
            stop = idx_q if (idx_b == -1 or idx_q < idx_b) else idx_b
            seg = s[pos:stop]
            for ch in seg:
                if ord(ch) < 32:
                    fail("unescaped control character in string")
            if seg:
                out.append(seg)
            pos = stop
            if s[pos] == '"':
                pos += 1
                return "".join(out)
            pos += 1
            if pos >= n:
                fail("unterminated escape")
            esc = s[pos]
            pos += 1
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
                if pos + 4 > n:
                    fail("truncated unicode escape")
                hx = s[pos:pos + 4]
                for c in hx:
                    if c not in "0123456789abcdefABCDEF":
                        fail("invalid unicode escape")
                code = int(hx, 16)
                pos += 4
                if 55296 <= code <= 57343:
                    fail("surrogate code point rejected")
                out.append(chr(code))
            else:
                fail("invalid escape sequence")
        fail("unterminated string")

    def parse_int():
        nonlocal pos
        start = pos
        if s[pos] == "-":
            pos += 1
            if pos >= n:
                fail("bare minus")
        if s[pos] == "0":
            pos += 1
            if pos < n and s[pos] in "0123456789":
                fail("leading zero in integer")
        elif s[pos] in "123456789":
            while pos < n and s[pos] in "0123456789":
                pos += 1
        else:
            fail("invalid number")
        if pos < n and s[pos] in ".eE":
            fail("floating-point number strictly forbidden")
        return int(s[start:pos])

    def parse_val(depth):
        nonlocal pos
        if depth > 64:
            fail("JSON nesting depth exceeded")
        skip_ws()
        if pos >= n:
            fail("unexpected EOF")
        ch = s[pos]
        if ch == '"':
            return parse_str()
        if ch == "{":
            pos += 1
            skip_ws()
            obj = {}
            if pos < n and s[pos] == "}":
                pos += 1
                return obj
            while True:
                skip_ws()
                k = parse_str()
                if k in obj:
                    fail("duplicate JSON key: " + k)
                skip_ws()
                if pos >= n or s[pos] != ":":
                    fail("expected colon")
                pos += 1
                v = parse_val(depth + 1)
                obj[k] = v
                skip_ws()
                if pos >= n:
                    fail("unterminated object")
                if s[pos] == "}":
                    pos += 1
                    return obj
                if s[pos] != ",":
                    fail("expected comma in object")
                pos += 1
        if ch == "[":
            pos += 1
            skip_ws()
            arr = []
            if pos < n and s[pos] == "]":
                pos += 1
                return arr
            while True:
                arr.append(parse_val(depth + 1))
                skip_ws()
                if pos >= n:
                    fail("unterminated array")
                if s[pos] == "]":
                    pos += 1
                    return arr
                if s[pos] != ",":
                    fail("expected comma in array")
                pos += 1
        if ch == "t":
            if s[pos:pos + 4] != "true":
                fail("invalid literal")
            pos += 4
            return True
        if ch == "f":
            if s[pos:pos + 5] != "false":
                fail("invalid literal")
            pos += 5
            return False
        if ch == "n":
            if s[pos:pos + 4] != "null":
                fail("invalid literal")
            pos += 4
            return None
        if ch == "-" or ch in "0123456789":
            return parse_int()
        fail("unexpected character in JSON")

    val = parse_val(0)
    skip_ws()
    if pos != n:
        fail("trailing characters after JSON root")
    return val


def canonical_json_str(v):
    if v is None:
        return "null"
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, int):
        return str(v)
    if isinstance(v, str):
        out = ['"']
        for ch in v:
            oc = ord(ch)
            if ch == '"':
                out.append('\\"')
            elif ch == "\\":
                out.append("\\\\")
            elif oc < 32:
                out.append("\\u" + format(oc, "04x"))
            else:
                out.append(ch)
        out.append('"')
        return "".join(out)
    if isinstance(v, list):
        return "[" + ",".join(canonical_json_str(x) for x in v) + "]"
    if isinstance(v, dict):
        items = []
        for k in sorted(v.keys()):
            items.append(canonical_json_str(k) + ":" + canonical_json_str(v[k]))
        return "{" + ",".join(items) + "}"
    fail("unsupported canonical JSON type")


def require_int(v, name):
    if isinstance(v, bool) or not isinstance(v, int):
        fail(name + " must be integer")
    return v


def require_frac_pair(v, name):
    if not isinstance(v, list) or len(v) != 2:
        fail(name + " must be [num, den]")
    num = require_int(v[0], name + "[0]")
    den = require_int(v[1], name + "[1]")
    if den <= 0:
        fail(name + " denominator must be positive")
    return Fraction(num, den)


# ---------------- Exact 80-Bit Pure-Integer Interval Arithmetic ----------------

def cdiv(a, b):
    return -((-a) // b)


def mul_up(a_pos, b_pos):
    return (a_pos * b_pos + MASK) >> BITS


def iv_from_frac(f):
    num = f.numerator << BITS
    den = f.denominator
    return (num // den, -((-num) // den))


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_mul(a, b):
    a0, a1 = a
    b0, b1 = b
    p1 = a0 * b0
    p2 = a0 * b1
    p3 = a1 * b0
    p4 = a1 * b1
    return (min(p1, p2, p3, p4) >> BITS, (max(p1, p2, p3, p4) + MASK) >> BITS)


def iv_sq(a):
    a0, a1 = a
    if a0 >= 0:
        return ((a0 * a0) >> BITS, (a1 * a1 + MASK) >> BITS)
    if a1 <= 0:
        return ((a1 * a1) >> BITS, (a0 * a0 + MASK) >> BITS)
    m = -a0 if (-a0) > a1 else a1
    return (0, (m * m + MASK) >> BITS)


def iv_scale_int(a, k):
    if k >= 0:
        return (a[0] * k, a[1] * k)
    return (a[1] * k, a[0] * k)


def iv_div_int(a, k):
    return (a[0] // k, cdiv(a[1], k))


def iv_div(a, b):
    b0, b1 = b
    if b0 <= 0 <= b1:
        fail("iv_div across zero")
    if b0 < 0:
        return iv_div(iv_neg(a), iv_neg(b))
    a0, a1 = a
    n0 = a0 << BITS
    n1 = a1 << BITS
    lo = min(n0 // b0, n0 // b1, n1 // b0, n1 // b1)
    hi = max(cdiv(n0, b0), cdiv(n0, b1), cdiv(n1, b0), cdiv(n1, b1))
    return (lo, hi)


def iv_sqrt(a):
    a0, a1 = a
    if a0 < 0:
        fail("iv_sqrt negative interval")
    lo = math.isqrt(a0 << BITS)
    hi = math.isqrt(a1 << BITS)
    if hi * hi < (a1 << BITS):
        hi += 1
    return (lo, hi)


def iv_abs_max(a):
    return -a[0] if (-a[0]) > a[1] else a[1]


def iv_exp_pt(v):
    if v < -(16 << BITS) or v > (16 << BITS):
        fail("iv_exp argument out of certified range")
    u_lo = v >> 5
    u_hi = (v + 31) >> 5
    u_iv = (u_lo, u_hi)
    s = (ONE, ONE)
    term = (ONE, ONE)
    for j in range(1, 25):
        term = iv_mul(term, u_iv)
        term = (term[0] // j, cdiv(term[1], j))
        s = iv_add(s, term)
    # Remainder for |u| <= 1/2 at j=25: (1/2)^25 * e^{1/2} / 25! < 3.2e-33 << 2^{-80}
    s = (s[0] - 2, s[1] + 2)
    for _ in range(5):
        s = iv_sq(s)
    return s


def iv_exp(x):
    return (iv_exp_pt(x[0])[0], iv_exp_pt(x[1])[1])


# ---------------- Layer 1: Exact Q LDL^T Strict Positive Definiteness ----------------

def exact_ldlt_pd(A_rat):
    n = len(A_rat)
    for i in range(n):
        for j in range(i + 1, n):
            if A_rat[i][j] != A_rat[j][i]:
                fail("matrix block not symmetric")
    L = [[Fraction(0)] * n for _ in range(n)]
    D = [Fraction(0)] * n
    for i in range(n):
        s = A_rat[i][i]
        for k in range(i):
            s -= L[i][k] * L[i][k] * D[k]
        if s <= 0:
            fail("LDL^T non-positive pivot")
        D[i] = s
        L[i][i] = Fraction(1)
        for j in range(i + 1, n):
            sj = A_rat[j][i]
            for k in range(i):
                sj -= L[j][k] * L[i][k] * D[k]
            L[j][i] = sj / s
    return min(D)


# ---------------- Layer 2: Exact Integer Sturm Sequences ----------------

def laguerre_monomials(D2):
    polys = [[Fraction(1)], [Fraction(1), Fraction(-1, 2)]]
    for k in range(1, D2):
        p_cur = polys[k]
        p_prv = polys[k - 1]
        nxt = [Fraction(0)] * (k + 2)
        for j, v in enumerate(p_cur):
            nxt[j] += v * Fraction(2 * k + 2, k + 2)
            nxt[j + 1] -= v * Fraction(1, k + 2)
        for j, v in enumerate(p_prv):
            nxt[j] -= v * Fraction(k, k + 2)
        polys.append(nxt)
    return polys


def laguerre_cheb_on_interval(D2, u_mid, u_half):
    def mul_t(p):
        out = [Fraction(0)] * (len(p) + 1)
        for j, v in enumerate(p):
            if v == 0:
                continue
            if j == 0:
                out[1] += v
            else:
                hv = v * Fraction(1, 2)
                out[j - 1] += hv
                out[j + 1] += hv
        return out

    polys = [[Fraction(1)], [Fraction(1) - Fraction(1, 2) * u_mid, -Fraction(1, 2) * u_half]]
    for k in range(1, D2):
        p_cur = polys[k]
        p_prv = polys[k - 1]
        tp = mul_t(p_cur)
        nxt = [Fraction(0)] * (k + 2)
        c_const = Fraction(2 * k + 2) - u_mid
        inv_k2 = Fraction(1, k + 2)
        for j, v in enumerate(p_cur):
            nxt[j] += v * c_const * inv_k2
        for j, v in enumerate(tp):
            nxt[j] -= v * u_half * inv_k2
        for j, v in enumerate(p_prv):
            nxt[j] -= v * Fraction(k, k + 2)
        polys.append(nxt)
    return polys


def poly_to_prim_int(coeffs_rat):
    lcm = 1
    for c in coeffs_rat:
        lcm = math.lcm(lcm, c.denominator)
    ints = [int(c.numerator * (lcm // c.denominator)) for c in coeffs_rat]
    while len(ints) > 1 and ints[-1] == 0:
        ints.pop()
    g = 0
    for v in ints:
        g = math.gcd(g, abs(v))
    if g > 1:
        ints = [v // g for v in ints]
    return ints


def poly_deriv_int(p):
    if len(p) <= 1:
        return [0]
    d = [i * p[i] for i in range(1, len(p))]
    g = 0
    for v in d:
        g = math.gcd(g, abs(v))
    if g > 1:
        d = [v // g for v in d]
    return d


def poly_neg_prem_sign_preserving(f, g):
    r = list(f)
    dg = len(g) - 1
    lc_g = g[-1]
    abs_lc = abs(lc_g)
    while len(r) - 1 >= dg and not (len(r) == 1 and r[0] == 0):
        dr = len(r) - 1
        shift = dr - dg
        lc_r = r[-1]
        if lc_r != 0:
            sgn_g = 1 if lc_g > 0 else -1
            mul_g = lc_r * sgn_g
            for i in range(dr):
                r[i] *= abs_lc
            for i in range(dg):
                r[shift + i] -= mul_g * g[i]
        r.pop()
        while len(r) > 1 and r[-1] == 0:
            r.pop()
    if len(r) == 1 and r[0] == 0:
        return [0]
    r = [-v for v in r]
    gc = 0
    for v in r:
        gc = math.gcd(gc, abs(v))
    if gc > 1:
        r = [v // gc for v in r]
    return r


def sturm_roots_on_pos_ray(p_int):
    if p_int[0] == 0:
        fail("Sturm polynomial vanishes at left endpoint")
    seq = [p_int, poly_deriv_int(p_int)]
    while len(seq[-1]) > 1:
        nxt = poly_neg_prem_sign_preserving(seq[-2], seq[-1])
        if len(nxt) == 1 and nxt[0] == 0:
            fail("Sturm polynomial is not squarefree")
        seq.append(nxt)

    def sv(vals):
        nz = [1 if v > 0 else -1 for v in vals if v != 0]
        return sum(1 for i in range(len(nz) - 1) if nz[i] * nz[i + 1] < 0)

    return sv([q[0] for q in seq]) - sv([q[-1] for q in seq]), len(seq)


def poly_shift_rational(p_int, num, den):
    d = len(p_int) - 1
    out = [0] * (d + 1)
    pw = [1]
    den_pow = den ** d
    for k in range(d + 1):
        coef = p_int[k] * den_pow
        for j, v in enumerate(pw):
            out[j] += coef * v
        if k < d:
            den_pow //= den
            npw = [0] * (len(pw) + 1)
            for j, v in enumerate(pw):
                npw[j] += v * num
                npw[j + 1] += v
            pw = npw
    gc = 0
    for v in out:
        gc = math.gcd(gc, abs(v))
    if gc > 1:
        out = [v // gc for v in out]
    return out


# ---------------- Layer 3: 1D Pair Inequality ----------------

def cheb_T_d01(t_iv, m, need_d1):
    T0 = [(ONE, ONE)] + [(0, 0)] * (m - 1)
    T1 = [(0, 0)] * m if need_d1 else None
    if m >= 2:
        T0[1] = t_iv
        if need_d1:
            T1[1] = (ONE, ONE)
    two_t = iv_scale_int(t_iv, 2)
    in_unit = (t_iv[0] >= -ONE and t_iv[1] <= ONE)
    for k in range(1, m - 1):
        v0 = iv_sub(iv_mul(two_t, T0[k]), T0[k - 1])
        if in_unit:
            v0 = (-ONE if v0[0] < -ONE else v0[0], ONE if v0[1] > ONE else v0[1])
        T0[k + 1] = v0
        if need_d1:
            v1 = iv_sub(iv_add(iv_scale_int(T0[k], 2), iv_mul(two_t, T1[k])), T1[k - 1])
            if in_unit:
                deg = k + 1
                lim = deg * deg * ONE
                v1 = (-lim if v1[0] < -lim else v1[0], lim if v1[1] > lim else v1[1])
            T1[k + 1] = v1
    return T0, T1


def verify_layer3_pair(D2, L, m, u_mid, u_half, c_rat, blks_rat):
    lag_ch = laguerre_cheb_on_interval(D2, u_mid, u_half)
    p_ch_rat = [Fraction(0)] * (D2 + 1)
    for k in range(D2 + 1):
        ck = c_rat[k]
        for j, v in enumerate(lag_ch[k]):
            p_ch_rat[j] += ck * v
    e_m92 = iv_exp(iv_from_frac(Fraction(-9, 2)))
    p_ch_iv = [iv_mul(e_m92, iv_from_frac(v)) for v in p_ch_rat]
    b_iv = [iv_from_frac(blks_rat[0][0][j + 1]) for j in range(m)]
    A_sum = [[Fraction(0)] * m for _ in range(m)]
    for l in range(L + 1):
        M = blks_rat[l]
        off = 1 if l == 0 else 0
        for i in range(m):
            for j in range(m):
                A_sum[i][j] += M[i + off][j + off]
    g_ch_rat = [Fraction(0)] * (2 * m - 1)
    for i in range(m):
        for j in range(m):
            hv = A_sum[i][j] * Fraction(1, 2)
            g_ch_rat[i + j] += hv
            g_ch_rat[abs(i - j)] += hv
    g_ch_iv = [iv_from_frac(v) for v in g_ch_rat]
    exp_slope_iv = iv_from_frac(Fraction(1, 4) * u_half)

    def eval_pair(t_iv, need_deriv):
        T0, T1 = cheb_T_d01(t_iv, D2 + 1, need_deriv)
        pval = (0, 0)
        pd = (0, 0)
        for j in range(D2 + 1):
            pval = iv_add(pval, iv_mul(p_ch_iv[j], T0[j]))
            if need_deriv:
                pd = iv_add(pd, iv_mul(p_ch_iv[j], T1[j]))
        bval = (0, 0)
        bd = (0, 0)
        for j in range(m):
            bval = iv_add(bval, iv_mul(b_iv[j], T0[j]))
            if need_deriv:
                bd = iv_add(bd, iv_mul(b_iv[j], T1[j]))
        gval = (0, 0)
        gd = (0, 0)
        for j in range(len(g_ch_iv)):
            gval = iv_add(gval, iv_mul(g_ch_iv[j], T0[j]))
            if need_deriv:
                gd = iv_add(gd, iv_mul(g_ch_iv[j], T1[j]))
        ex = iv_exp(iv_mul(exp_slope_iv, iv_add(t_iv, (ONE, ONE))))
        two_ex = iv_scale_int(ex, 2)
        val = iv_add(iv_add(pval, iv_mul(two_ex, bval)), gval)
        if not need_deriv:
            return val
        dv = iv_add(iv_add(pd, iv_mul(two_ex, iv_add(iv_mul(exp_slope_iv, bval), bd))), gd)
        return val, dv

    stack = [(-ONE, ONE, 0)]
    leaves = 0
    max_ub = -(1 << 120)
    while stack:
        t0, t1, dep = stack.pop()
        tm = (t0 + t1) >> 1
        h = (tm - t0) if (tm - t0) >= (t1 - tm) else (t1 - tm)
        fm = eval_pair((tm, tm), False)
        if fm[0] >= 0:
            fail("Layer 3 F_pair non-negative witness point found")
        _, dv = eval_pair((t0, t1), True)
        ub = fm[1] + mul_up(iv_abs_max(dv), h)
        if ub < 0:
            leaves += 1
            if ub > max_ub:
                max_ub = ub
            continue
        if dep >= 24:
            fail("Layer 3 F_pair B&B depth exceeded")
        stack.append((t0, tm, dep + 1))
        stack.append((tm, t1, dep + 1))
    return leaves, max_ub


# ---------------- Pure-Integer 80-Bit Degree-3 Taylor Model (TM3) ----------------

TM3_MONOS = (
    (0, 0, 0),
    (1, 0, 0), (0, 1, 0), (0, 0, 1),
    (2, 0, 0), (1, 1, 0), (1, 0, 1), (0, 2, 0), (0, 1, 1), (0, 0, 2),
    (3, 0, 0), (2, 1, 0), (2, 0, 1), (1, 2, 0), (1, 1, 1), (1, 0, 2),
    (0, 3, 0), (0, 2, 1), (0, 1, 2), (0, 0, 3),
)
TM3_IDX = {mono: i for i, mono in enumerate(TM3_MONOS)}
TM3_KEEP = [[] for _ in range(20)]
TM3_TAIL = []
for _i, (_p1, _q1, _r1) in enumerate(TM3_MONOS):
    for _j, (_p2, _q2, _r2) in enumerate(TM3_MONOS):
        if _p1 + _q1 + _r1 + _p2 + _q2 + _r2 <= 3:
            TM3_KEEP[TM3_IDX[(_p1 + _p2, _q1 + _q2, _r1 + _r2)]].append((_i, _j))
        else:
            TM3_TAIL.append((_i, _j))
TM3_PQ = [(p, q, TM3_IDX[(p, q, 0)]) for p in range(4) for q in range(4 - p)]
TM3_PQ_IDX = [[TM3_IDX.get((p, q, 0), -1) for q in range(4)] for p in range(4)]
TM3_PERM_UWV = [TM3_IDX[(p, r, q)] for (p, q, r) in TM3_MONOS]
TM3_PERM_VWU_SRC = [TM3_IDX[(q, r, p)] for (p, q, r) in TM3_MONOS]

HALF_IV = (ONE >> 1, ONE >> 1)
SIXTH_IV = iv_from_frac(Fraction(1, 6))
RSQ_C1 = (-(ONE >> 1), -(ONE >> 1))
RSQ_C2 = iv_from_frac(Fraction(3, 8))
RSQ_C3 = iv_from_frac(Fraction(-5, 16))
RSQ_35_128 = iv_from_frac(Fraction(35, 128))
BETA_IV = (ONE >> 2, ONE >> 2)


def tm3_const(val):
    c = [(0, 0)] * 20
    c[0] = val
    return (c, 0)


def tm3_var(mid, rad, axis):
    c = [(0, 0)] * 20
    c[0] = mid
    c[axis] = (rad, rad)
    return (c, 0)


def tm3_add(a, b):
    ca, ra = a
    cb, rb = b
    return ([(ca[i][0] + cb[i][0], ca[i][1] + cb[i][1]) for i in range(20)], ra + rb)


def tm3_sub(a, b):
    ca, ra = a
    cb, rb = b
    return ([(ca[i][0] - cb[i][1], ca[i][1] - cb[i][0]) for i in range(20)], ra + rb)


def tm3_scale(a, s):
    ca, ra = a
    return ([iv_mul(ca[i], s) for i in range(20)], mul_up(ra, iv_abs_max(s)))


def tm3_poly_bound(c):
    s = 0
    for a0, a1 in c:
        s += (-a0 if (-a0) > a1 else a1)
    return s


def tm3_nonconst_bound(c):
    s = 0
    for i in range(1, 20):
        a0, a1 = c[i]
        s += (-a0 if (-a0) > a1 else a1)
    return s


def tm3_mul(a, b):
    ca, ra = a
    cb, rb = b
    out = [(0, 0)] * 20
    for k in range(20):
        s0 = 0
        s1 = 0
        for i, j in TM3_KEEP[k]:
            a0, a1 = ca[i]
            b0, b1 = cb[j]
            if (a0 or a1) and (b0 or b1):
                p1 = a0 * b0
                p2 = a0 * b1
                p3 = a1 * b0
                p4 = a1 * b1
                s0 += min(p1, p2, p3, p4) >> BITS
                s1 += (max(p1, p2, p3, p4) + MASK) >> BITS
        out[k] = (s0, s1)
    tail = 0
    for i, j in TM3_TAIL:
        a0, a1 = ca[i]
        b0, b1 = cb[j]
        if (a0 or a1) and (b0 or b1):
            ma = -a0 if (-a0) > a1 else a1
            mb = -b0 if (-b0) > b1 else b1
            tail += (ma * mb + MASK) >> BITS
    ba = tm3_poly_bound(ca)
    bb = tm3_poly_bound(cb)
    rem = tail + mul_up(ba, rb) + mul_up(bb, ra) + mul_up(ra, rb)
    return (out, rem)


def tm3_exp(a):
    ca, ra = a
    a0 = ca[0]
    yc = list(ca)
    yc[0] = (0, 0)
    y = (yc, ra)
    delta = tm3_nonconst_bound(ca) + ra
    if delta > (4 << BITS):
        return None
    y2 = tm3_mul(y, y)
    y3 = tm3_mul(y2, y)
    out = [(0, 0)] * 20
    y2c = y2[0]
    y3c = y3[0]
    for i in range(20):
        base = (ONE, ONE) if i == 0 else (0, 0)
        out[i] = iv_add(iv_add(base, yc[i]), iv_add(iv_mul(HALF_IV, y2c[i]), iv_mul(SIXTH_IV, y3c[i])))
    ed_hi = iv_exp((delta, delta))[1]
    d2 = mul_up(delta, delta)
    d4 = mul_up(d2, d2)
    tail = cdiv(mul_up(ed_hi, d4), 24)
    rem_in = ra + cdiv(y2[1], 2) + cdiv(y3[1], 6) + tail
    return tm3_scale((out, rem_in), iv_exp(a0))


def tm3_rsqrt(a):
    ca, ra = a
    a0 = ca[0]
    if a0[0] <= 0:
        return None
    inv_a0 = iv_div((ONE, ONE), a0)
    zc = list(ca)
    zc[0] = (0, 0)
    z = tm3_scale((zc, ra), inv_a0)
    rho = tm3_nonconst_bound(z[0]) + z[1]
    if rho >= (ONE - (ONE >> 4)):
        return None
    z2 = tm3_mul(z, z)
    z3 = tm3_mul(z2, z)
    out = [(0, 0)] * 20
    z0c = z[0]
    z2c = z2[0]
    z3c = z3[0]
    for i in range(20):
        base = (ONE, ONE) if i == 0 else (0, 0)
        out[i] = iv_add(iv_add(base, iv_mul(RSQ_C1, z0c[i])), iv_add(iv_mul(RSQ_C2, z2c[i]), iv_mul(RSQ_C3, z3c[i])))
    omr = (ONE - rho, ONE - rho)
    omr4 = iv_sq(iv_sq(omr))
    denom = iv_mul(omr4, iv_sqrt(omr))
    rho2 = mul_up(rho, rho)
    rho4 = mul_up(rho2, rho2)
    tail = iv_div(iv_mul(RSQ_35_128, (rho4, rho4)), denom)[1]
    rem_in = cdiv(z[1], 2) + cdiv(3 * z2[1], 8) + cdiv(5 * z3[1], 16) + tail
    rsq0 = iv_div((ONE, ONE), iv_sqrt(a0))
    return tm3_scale((out, rem_in), rsq0)


def tm3_upper_and_splits(tm):
    c, rem = tm
    ub = c[0][1] + rem
    s1 = 0
    s2 = 0
    s3 = 0
    for li, qi, ax in ((1, 4, 1), (2, 7, 2), (3, 9, 3)):
        gabs = iv_abs_max(c[li])
        qh = c[qi][1]
        if qh >= 0:
            contrib = gabs + qh
        else:
            k = -qh
            if gabs <= 2 * k:
                contrib = cdiv(gabs * gabs, 4 * k)
            else:
                contrib = gabs - k
        ub += contrib
        sc = gabs + (qh if qh > 0 else 0)
        if ax == 1:
            s1 += sc
        elif ax == 2:
            s2 += sc
        else:
            s3 += sc
    for i in (5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19):
        p, q, r = TM3_MONOS[i]
        cu = iv_abs_max(c[i])
        ub += cu
        d = p + q + r
        s1 += (cu * p) // d
        s2 += (cu * q) // d
        s3 += (cu * r) // d
    return ub, s1, s2, s3


def cheb_scaled_table(t_mid, h_t, m):
    M = [[(0, 0)] * m for _ in range(m)]
    M[0][0] = (ONE, ONE)
    if m >= 2:
        M[1][0] = t_mid
        M[1][1] = h_t
    a0 = iv_scale_int(t_mid, 2)
    a1 = iv_scale_int(h_t, 2)
    for k in range(1, m - 1):
        row_k = M[k]
        row_km1 = M[k - 1]
        row_kp1 = M[k + 1]
        for p in range(k + 2):
            v = iv_mul(a0, row_k[p]) if p <= k else (0, 0)
            if p > 0:
                v = iv_add(v, iv_mul(a1, row_k[p - 1]))
            if p <= k - 1:
                v = iv_sub(v, row_km1[p])
            row_kp1[p] = v
    return M


def P_taylor_table(tau_mid, L):
    U = [[(0, 0)] * (L + 1) for _ in range(L + 1)]
    U[0][0] = (ONE, ONE)
    a0 = iv_scale_int(tau_mid, 2)
    a1 = (2 * ONE, 2 * ONE)
    if L >= 1:
        U[1][0] = a0
        U[1][1] = a1
    for l in range(1, L):
        row_l = U[l]
        row_lm1 = U[l - 1]
        row_lp1 = U[l + 1]
        for r in range(l + 2):
            v = iv_mul(a0, row_l[r]) if r <= l else (0, 0)
            if r > 0:
                v = iv_add(v, iv_mul(a1, row_l[r - 1]))
            if r <= l - 1:
                v = iv_sub(v, row_lm1[r])
            row_lp1[r] = v
    for l in range(1, L + 1):
        row_l = U[l]
        lp1 = l + 1
        for r in range(l + 1):
            row_l[r] = iv_div_int(row_l[r], lp1)
    return U


def eval_ktilde_tm3(tau_tm, alpha, beta_t, L, m, A_sub, A_abs_sum):
    tc, tr = tau_tm
    tau0 = tc[0]
    dtc = list(tc)
    dtc[0] = (0, 0)
    dt = (dtc, tr)
    dt_bound = tm3_nonconst_bound(tc) + tr
    if dt_bound > (ONE >> 1):
        return None
    dt2 = tm3_mul(dt, dt)
    dt3 = tm3_mul(dt2, dt)
    gamma = P_taylor_table(tau0, L)

    dt_pows = [ONE] * (L + 1)
    for r in range(1, L + 1):
        dt_pows[r] = mul_up(dt_pows[r - 1], dt_bound)

    a_abs = [[(-a0 if (-a0) > a1 else a1) for (a0, a1) in row] for row in alpha]
    b_abs = [[(-b0 if (-b0) > b1 else b1) for (b0, b1) in row] for row in beta_t]
    a_suf = [[0] * m for _ in range(5)]
    b_suf = [[0] * m for _ in range(5)]
    for k in range(5):
        ak = a_suf[k]
        bk = b_suf[k]
        for i in range(k, m):
            s_a = 0
            s_b = 0
            ra = a_abs[i]
            rb = b_abs[i]
            for p in range(k, i + 1):
                s_a += ra[p]
                s_b += rb[p]
            ak[i] = s_a
            bk[i] = s_b
    b_suf0 = b_suf[0]

    M_c = [[(0, 0)] * 20 for _ in range(4)]
    M_rem = [0, 0, 0, 0]
    rmax = 4 if L >= 3 else (L + 1)

    for r in range(rmax):
        d_r = 3 - r
        gl_vals = [gamma[l][r] for l in range(r, L + 1)]
        G = [[(0, 0)] * m for _ in range(m)]
        for i in range(m):
            Gi = G[i]
            for j in range(i, m):
                lo = 0
                hi = 0
                for idx_l in range(L + 1 - r):
                    k = A_sub[r + idx_l][i][j]
                    if k:
                        g0, g1 = gl_vals[idx_l]
                        if k >= 0:
                            lo += k * g0
                            hi += k * g1
                        else:
                            lo += k * g1
                            hi += k * g0
                gij = (lo >> BITS, (hi + MASK) >> BITS)
                Gi[j] = gij
                G[j][i] = gij

        s_rem = 0
        Mr = M_c[r]
        p_lim = d_r + 1 if (d_r + 1) < m else m
        for p in range(p_lim):
            Bp = [(0, 0)] * m
            for j in range(m):
                lo = 0
                hi = 0
                for i in range(p, m):
                    a0, a1 = alpha[i][p]
                    g0, g1 = G[i][j]
                    if (a0 or a1) and (g0 or g1):
                        p1 = a0 * g0
                        p2 = a0 * g1
                        p3 = a1 * g0
                        p4 = a1 * g1
                        m1 = p1 if p1 < p2 else p2
                        m2 = p3 if p3 < p4 else p4
                        lo += m1 if m1 < m2 else m2
                        x1 = p1 if p1 > p2 else p2
                        x2 = p3 if p3 > p4 else p4
                        hi += x1 if x1 > x2 else x2
                Bp[j] = (lo >> BITS, (hi + MASK) >> BITS)

            q_max = d_r - p
            q_lim = q_max + 1 if (q_max + 1) < m else m
            pq_row = TM3_PQ_IDX[p]
            for q in range(q_lim):
                lo = 0
                hi = 0
                for j in range(q, m):
                    a0, a1 = Bp[j]
                    b0, b1 = beta_t[j][q]
                    if (a0 or a1) and (b0 or b1):
                        p1 = a0 * b0
                        p2 = a0 * b1
                        p3 = a1 * b0
                        p4 = a1 * b1
                        m1 = p1 if p1 < p2 else p2
                        m2 = p3 if p3 < p4 else p4
                        lo += m1 if m1 < m2 else m2
                        x1 = p1 if p1 > p2 else p2
                        x2 = p3 if p3 > p4 else p4
                        hi += x1 if x1 > x2 else x2
                Mr[pq_row[q]] = (lo >> BITS, (hi + MASK) >> BITS)

            q_cut = q_max + 1
            if q_cut < m:
                bk = b_suf[q_cut]
                for j in range(q_cut, m):
                    b0, b1 = Bp[j]
                    ba = -b0 if (-b0) > b1 else b1
                    s_rem += mul_up(ba, bk[j])

        p_cut = d_r + 1
        if p_cut < m:
            ak = a_suf[p_cut]
            for i in range(p_cut, m):
                ai_suf = ak[i]
                if ai_suf:
                    Gi = G[i]
                    row_acc = 0
                    for j in range(m):
                        g0, g1 = Gi[j]
                        ga = -g0 if (-g0) > g1 else g1
                        row_acc += mul_up(ga, b_suf0[j])
                    s_rem += mul_up(ai_suf, row_acc)

        M_rem[r] = s_rem

    rem_tail_r = 0
    if L >= 4:
        a_max = max(a_suf[0])
        b_max = max(b_suf0)
        ab_max = mul_up(a_max, b_max)
        for l in range(4, L + 1):
            gl_row = gamma[l]
            pr_tail = 0
            for r in range(4, l + 1):
                g0, g1 = gl_row[r]
                ga = -g0 if (-g0) > g1 else g1
                pr_tail += mul_up(ga, dt_pows[r])
            rem_tail_r += mul_up(A_abs_sum[l], mul_up(ab_max, pr_tail))

    res = (M_c[0], M_rem[0] + rem_tail_r)
    res = tm3_add(res, tm3_mul((M_c[1], M_rem[1]), dt))
    res = tm3_add(res, tm3_mul((M_c[2], M_rem[2]), dt2))
    res = tm3_add(res, tm3_mul((M_c[3], M_rem[3]), dt3))
    return res


# ---------------- Layer 4: 3D All-Short Cyclic TM3 B&B ----------------

def verify_layer4_short(L, m, rho0, rho1, u_mid, u_half, A_sub):
    A_abs_sum = [sum((-x if x < 0 else x) for row in Al for x in row) for Al in A_sub]
    rho0_iv = iv_from_frac(rho0)
    rho1_iv = iv_from_frac(rho1)
    u_mid_iv = iv_from_frac(u_mid)
    inv_u_half = iv_from_frac(Fraction(1, 1) / u_half)
    u_lo = rho0_iv[0]
    u_hi = rho1_iv[1]

    stack = [(u_lo, u_hi, u_lo, u_hi, u_lo, u_hi, 0)]
    leaves = 0
    pruned = 0
    max_ub = -(1 << 120)

    while stack:
        u0, u1, v0, v1, w0, w1, dep = stack.pop()
        if u0 > v1 or v0 > w1 or u0 > w1:
            pruned += 1
            continue
        if v0 < u0:
            v0 = u0
        if w0 < v0:
            w0 = v0
        if v1 > w1:
            v1 = w1
        if u1 > v1:
            u1 = v1
        if u0 > u1 or v0 > v1 or w0 > w1:
            pruned += 1
            continue

        um = (u0 + u1) >> 1
        hu = (um - u0) if (um - u0) >= (u1 - um) else (u1 - um)
        vm = (v0 + v1) >> 1
        hv = (vm - v0) if (vm - v0) >= (v1 - vm) else (v1 - vm)
        wm = (w0 + w1) >> 1
        hw = (wm - w0) if (wm - w0) >= (w1 - wm) else (w1 - wm)

        au = cheb_scaled_table(iv_mul(iv_sub((um, um), u_mid_iv), inv_u_half), iv_mul((hu, hu), inv_u_half), m)
        av = cheb_scaled_table(iv_mul(iv_sub((vm, vm), u_mid_iv), inv_u_half), iv_mul((hv, hv), inv_u_half), m)
        aw = cheb_scaled_table(iv_mul(iv_sub((wm, wm), u_mid_iv), inv_u_half), iv_mul((hw, hw), inv_u_half), m)

        def one_term(am, ha, bm, hb, cm, hc, ta, tb):
            a_tm = tm3_var((am, am), ha, 1)
            b_tm = tm3_var((bm, bm), hb, 2)
            c_tm = tm3_var((cm, cm), hc, 3)
            rsq = tm3_rsqrt(tm3_mul(a_tm, b_tm))
            if rsq is None:
                return None
            tau = tm3_scale(tm3_mul(tm3_sub(tm3_add(a_tm, b_tm), c_tm), rsq), HALF_IV)
            kt = eval_ktilde_tm3(tau, ta, tb, L, m, A_sub, A_abs_sum)
            if kt is None:
                return None
            ec = tm3_exp(tm3_scale(tm3_var(iv_sub((cm, cm), (wm, wm)), hc, 3), BETA_IV))
            if ec is None:
                return None
            return tm3_mul(ec, kt)

        t1 = one_term(um, hu, vm, hv, wm, hw, au, av)
        t2 = one_term(um, hu, wm, hw, vm, hv, au, aw) if t1 is not None else None
        t3 = one_term(vm, hv, wm, hw, um, hu, av, aw) if t2 is not None else None

        if t1 is None or t2 is None or t3 is None:
            if dep >= 44:
                fail("Layer 4 Short TM3 B&B depth exceeded")
            if hu >= hv and hu >= hw:
                stack.append((u0, um, v0, v1, w0, w1, dep + 1))
                stack.append((um, u1, v0, v1, w0, w1, dep + 1))
            elif hv >= hw:
                stack.append((u0, u1, v0, vm, w0, w1, dep + 1))
                stack.append((u0, u1, vm, v1, w0, w1, dep + 1))
            else:
                stack.append((u0, u1, v0, v1, w0, wm, dep + 1))
                stack.append((u0, u1, v0, v1, wm, w1, dep + 1))
            continue

        c1, r1 = t1
        c2, r2 = t2
        c3, r3 = t3
        c_sum = [iv_add(iv_add(c1[i], c2[TM3_PERM_UWV[i]]), c3[TM3_PERM_VWU_SRC[i]]) for i in range(20)]
        res = (c_sum, r1 + r2 + r3)

        if c_sum[0][0] >= 0:
            fail("Layer 4 Short non-negative witness point found")

        ub, sc1, sc2, sc3 = tm3_upper_and_splits(res)
        if ub < 0:
            leaves += 1
            if ub > max_ub:
                max_ub = ub
            continue
        if dep >= 44:
            fail("Layer 4 Short TM3 B&B depth exceeded")

        if res[1] * 4 > (sc1 + sc2 + sc3):
            wu = u1 - u0
            wv = v1 - v0
            ww = w1 - w0
            if wu >= wv and wu >= ww and wu > 1:
                stack.append((u0, um, v0, v1, w0, w1, dep + 1))
                stack.append((um, u1, v0, v1, w0, w1, dep + 1))
            elif wv >= ww and wv > 1:
                stack.append((u0, u1, v0, vm, w0, w1, dep + 1))
                stack.append((u0, u1, vm, v1, w0, w1, dep + 1))
            else:
                stack.append((u0, u1, v0, v1, w0, wm, dep + 1))
                stack.append((u0, u1, v0, v1, wm, w1, dep + 1))
        elif sc1 >= sc2 and sc1 >= sc3 and (u1 - u0) > 1:
            stack.append((u0, um, v0, v1, w0, w1, dep + 1))
            stack.append((um, u1, v0, v1, w0, w1, dep + 1))
        elif sc2 >= sc3 and (v1 - v0) > 1:
            stack.append((u0, u1, v0, vm, w0, w1, dep + 1))
            stack.append((u0, u1, vm, v1, w0, w1, dep + 1))
        else:
            stack.append((u0, u1, v0, v1, w0, wm, dep + 1))
            stack.append((u0, u1, v0, v1, wm, w1, dep + 1))

    return leaves, pruned, max_ub


# ---------------- Layer 5: 3D Boundary-Conforming Far TM3 B&B ----------------

def verify_layer5_far(L, m, rho0, rho1, u_mid, u_half, A_sub):
    A_abs_sum = [sum((-x if x < 0 else x) for row in Al for x in row) for Al in A_sub]
    rho0_iv = iv_from_frac(rho0)
    rho1_iv = iv_from_frac(rho1)
    u_mid_iv = iv_from_frac(u_mid)
    inv_u_half = iv_from_frac(Fraction(1, 1) / u_half)
    u_lo = rho0_iv[0]
    u_hi = rho1_iv[1]

    stack = [(u_lo, u_hi, u_lo, u_hi, 0, ONE, 0)]
    leaves = 0
    pruned = 0
    max_ub = -(1 << 120)

    while stack:
        u0, u1, v0, v1, s0, s1, dep = stack.pop()
        if u0 > v1:
            pruned += 1
            continue
        if v0 < u0:
            v0 = u0
        if u1 > v1:
            u1 = v1
        if u0 > u1 or v0 > v1:
            pruned += 1
            continue

        um = (u0 + u1) >> 1
        hu = (um - u0) if (um - u0) >= (u1 - um) else (u1 - um)
        vm = (v0 + v1) >> 1
        hv = (vm - v0) if (vm - v0) >= (v1 - vm) else (v1 - vm)
        sm = (s0 + s1) >> 1
        hs = (sm - s0) if (sm - s0) >= (s1 - sm) else (s1 - sm)

        au = cheb_scaled_table(iv_mul(iv_sub((um, um), u_mid_iv), inv_u_half), iv_mul((hu, hu), inv_u_half), m)
        av = cheb_scaled_table(iv_mul(iv_sub((vm, vm), u_mid_iv), inv_u_half), iv_mul((hv, hv), inv_u_half), m)
        u_tm = tm3_var((um, um), hu, 1)
        v_tm = tm3_var((vm, vm), hv, 2)
        s_tm = tm3_var((sm, sm), hs, 3)

        rsq = tm3_rsqrt(tm3_mul(u_tm, v_tm))
        if rsq is None:
            if dep >= 44:
                fail("Layer 5 Far TM3 B&B depth exceeded")
            if hu >= hv:
                stack.append((u0, um, v0, v1, s0, s1, dep + 1))
                stack.append((um, u1, v0, v1, s0, s1, dep + 1))
            else:
                stack.append((u0, u1, v0, vm, s0, s1, dep + 1))
                stack.append((u0, u1, vm, v1, s0, s1, dep + 1))
            continue

        tmax_tm = tm3_scale(tm3_mul(tm3_sub(tm3_add(u_tm, v_tm), tm3_const(rho1_iv)), rsq), HALF_IV)
        span_tm = tm3_add(tmax_tm, tm3_const((ONE, ONE)))
        tau_tm = tm3_add(tm3_const((-ONE, -ONE)), tm3_mul(s_tm, span_tm))
        res = eval_ktilde_tm3(tau_tm, au, av, L, m, A_sub, A_abs_sum)
        if res is None:
            if dep >= 44:
                fail("Layer 5 Far TM3 B&B depth exceeded")
            wu = u1 - u0
            wv = v1 - v0
            ws = (s1 - s0) * 24
            if ws >= wu and ws >= wv and (s1 - s0) > 1:
                stack.append((u0, u1, v0, v1, s0, sm, dep + 1))
                stack.append((u0, u1, v0, v1, sm, s1, dep + 1))
            elif wu >= wv and (u1 - u0) > 1:
                stack.append((u0, um, v0, v1, s0, s1, dep + 1))
                stack.append((um, u1, v0, v1, s0, s1, dep + 1))
            else:
                stack.append((u0, u1, v0, vm, s0, s1, dep + 1))
                stack.append((u0, u1, vm, v1, s0, s1, dep + 1))
            continue

        if res[0][0][0] >= 0:
            fail("Layer 5 Far non-negative witness point found")

        ub, sc1, sc2, sc3 = tm3_upper_and_splits(res)
        if ub < 0:
            leaves += 1
            if ub > max_ub:
                max_ub = ub
            continue
        if dep >= 44:
            fail("Layer 5 Far TM3 B&B depth exceeded")

        if res[1] * 4 > (sc1 + sc2 + sc3):
            wu = u1 - u0
            wv = v1 - v0
            ws = (s1 - s0) * 24
            if ws >= wu and ws >= wv and (s1 - s0) > 1:
                stack.append((u0, u1, v0, v1, s0, sm, dep + 1))
                stack.append((u0, u1, v0, v1, sm, s1, dep + 1))
            elif wu >= wv and (u1 - u0) > 1:
                stack.append((u0, um, v0, v1, s0, s1, dep + 1))
                stack.append((um, u1, v0, v1, s0, s1, dep + 1))
            else:
                stack.append((u0, u1, v0, vm, s0, s1, dep + 1))
                stack.append((u0, u1, vm, v1, s0, s1, dep + 1))
        elif sc3 >= sc1 and sc3 >= sc2 and (s1 - s0) > 1:
            stack.append((u0, u1, v0, v1, s0, sm, dep + 1))
            stack.append((u0, u1, v0, v1, sm, s1, dep + 1))
        elif sc1 >= sc2 and (u1 - u0) > 1:
            stack.append((u0, um, v0, v1, s0, s1, dep + 1))
            stack.append((um, u1, v0, v1, s0, s1, dep + 1))
        else:
            stack.append((u0, u1, v0, vm, s0, s1, dep + 1))
            stack.append((u0, u1, vm, v1, s0, s1, dep + 1))

    return leaves, pruned, max_ub


# ---------------- Master Certificate Replay ----------------

def verify_cert_object(cert, run_heavy=True):
    if not isinstance(cert, dict):
        fail("certificate root must be JSON object")
    if set(cert.keys()) != EXPECTED_TOP_KEYS:
        fail("unexpected or missing top-level certificate keys")
    if cert["schema_version"] != EXPECTED_SCHEMA:
        fail("schema_version mismatch")
    if cert["wr_id"] != 87 or cert["constant_id"] != "C_36a" or cert["direction"] != "UB":
        fail("wrong WR metadata")
    if cert["unconditional"] is not True:
        fail("unconditional flag must be true")
    if cert["dimension"] != 4:
        fail("dimension must be 4")
    if cert["interval_bits"] != BITS:
        fail("interval_bits must be 80")

    sota_ref = cert["sota_reference"]
    if not isinstance(sota_ref, dict):
        fail("missing sota_reference")
    sota_sha = sha256_hex(canonical_json_str(sota_ref).encode("utf-8"))
    if sota_sha != EXPECTED_SOTA_SHA256 or cert["sota_reference_sha256"] != EXPECTED_SOTA_SHA256:
        fail("sota_reference SHA-256 mismatch")
    sota_val = require_frac_pair(sota_ref.get("sota_value_exact"), "sota_value_exact")

    rho0 = require_frac_pair(cert["rho0_exact"], "rho0_exact")
    r_s = require_frac_pair(cert["r_s_exact"], "r_s_exact")
    R_rat = require_frac_pair(cert["R_ratio_exact"], "R_ratio_exact")
    R_s = require_frac_pair(cert["R_s_exact"], "R_s_exact")
    rho1 = require_frac_pair(cert["rho1_exact"], "rho1_exact")
    beta = require_frac_pair(cert["beta_exact"], "beta_exact")
    if rho0 != Fraction(9, 1) or r_s != Fraction(3, 1) or beta != Fraction(1, 4):
        fail("unsupported geometry constants (require rho0=9, r_s=3, beta=1/4)")
    if not (Fraction(1, 1) < R_rat < Fraction(2, 1)):
        fail("R/r must satisfy 1 < R/r < 2 for pure-tetrahedron all-short domain")
    if R_s != r_s * R_rat or rho1 != R_s * R_s:
        fail("inconsistent R_s / rho1 geometry")

    D2 = require_int(cert["D2"], "D2")
    L = require_int(cert["L"], "L")
    m = require_int(cert["m_radial"], "m_radial")
    den_bits = require_int(cert["coeff_den_bits"], "coeff_den_bits")
    if D2 < 5 or D2 > 127 or (D2 % 2) != 1 or L < 1 or L > 64 or m < 2 or m > 32:
        fail("invalid basis degrees (D2 odd in [5, 127], L in [1, 64], m in [2, 32])")
    if den_bits < 16 or den_bits > BITS:
        fail("coeff_den_bits out of [16, 80]")
    DEN = 1 << den_bits
    shift_up = BITS - den_bits

    c_num = cert["c_laguerre_num"]
    if not isinstance(c_num, list) or len(c_num) != D2 + 1:
        fail("c_laguerre_num length mismatch")
    c_ints = [require_int(v, "c_laguerre_num") for v in c_num]
    alt_sum = sum((v if (k % 2 == 0) else -v) for k, v in enumerate(c_ints))
    if alt_sum != DEN:
        fail("Laguerre Fourier normalization Q(0) == 1 violated")
    c_rat = [Fraction(v, DEN) for v in c_ints]

    A_raw = cert["A_blocks_num"]
    if not isinstance(A_raw, list) or len(A_raw) != L + 1:
        fail("A_blocks_num length mismatch")
    blks_rat = []
    A_sub_int = []
    for l in range(L + 1):
        sz = (m + 1) if l == 0 else m
        blk = A_raw[l]
        if not isinstance(blk, list) or len(blk) != sz:
            fail("A_blocks_num block row count mismatch")
        M_rat = []
        for row in blk:
            if not isinstance(row, list) or len(row) != sz:
                fail("A_blocks_num block col count mismatch")
            M_rat.append([Fraction(require_int(v, "A_entry"), DEN) for v in row])
        blks_rat.append(M_rat)
        off = 1 if l == 0 else 0
        if shift_up < 0 or shift_up > 64:
            fail("invalid A_entry scaling shift")
        magnitude_cap = 1 << (100 - shift_up)
        sub_m = []
        for i in range(m):
            srow = []
            for j in range(m):
                v = require_int(blk[i + off][j + off], "A_entry")
                if abs(v) > magnitude_cap:
                    fail("A_entry magnitude exceeds safe pre-shift cap")
                srow.append(v << shift_up)
            sub_m.append(srow)
        A_sub_int.append(sub_m)

    exact_bound = Fraction(81, 128) * (sum(c_rat) + blks_rat[0][0][0])
    claimed_ub = require_frac_pair(cert["claimed_bound_exact"], "claimed_bound_exact")
    if not (exact_bound <= claimed_ub < sota_val):
        fail("exact_bound <= claimed_bound_exact < sota_value_exact failed")

    min_pivot = None
    for l in range(L + 1):
        mp = exact_ldlt_pd(blks_rat[l])
        if min_pivot is None or mp < min_pivot:
            min_pivot = mp

    lag = laguerre_monomials(D2)
    P_rat = [Fraction(0)] * (D2 + 1)
    Q_rat = [Fraction(0)] * (D2 + 1)
    for k in range(D2 + 1):
        ck = c_rat[k]
        qk = ck if (k % 2 == 0) else -ck
        for j, v in enumerate(lag[k]):
            P_rat[j] += ck * v
            Q_rat[j] += qk * v
    Q_int = poly_to_prim_int(Q_rat)
    P_int = poly_to_prim_int(P_rat)
    P_sh = poly_shift_rational(P_int, rho1.numerator, rho1.denominator)
    if Q_int[0] <= 0 or Q_int[-1] <= 0:
        fail("Layer 2 Q(0) or leading coeff not positive")
    rq, len_q = sturm_roots_on_pos_ray(Q_int)
    if rq != 0:
        fail("Layer 2 Q(w) has positive real root")
    if P_sh[0] >= 0 or P_sh[-1] >= 0:
        fail("Layer 2 P(rho1) or leading coeff not negative")
    rp, len_p = sturm_roots_on_pos_ray(P_sh)
    if rp != 0:
        fail("Layer 2 P(z) has real root on (rho1, inf)")

    u_mid = (rho1 + rho0) * Fraction(1, 2)
    u_half = (rho1 - rho0) * Fraction(1, 2)

    pair_leaves, pair_max_ub = verify_layer3_pair(D2, L, m, u_mid, u_half, c_rat, blks_rat)

    if not run_heavy:
        return {"A_sub_int": A_sub_int, "P_sh": P_sh, "rho0": rho0, "rho1": rho1, "R_rat": R_rat, "u_mid": u_mid, "u_half": u_half, "L": L, "m": m}

    short_leaves, short_pruned, short_max_ub = verify_layer4_short(L, m, rho0, rho1, u_mid, u_half, A_sub_int)
    far_leaves, far_pruned, far_max_ub = verify_layer5_far(L, m, rho0, rho1, u_mid, u_half, A_sub_int)

    return {
        "exact_bound": exact_bound,
        "claimed_ub": claimed_ub,
        "sota_val": sota_val,
        "min_pivot": min_pivot,
        "sturm_q_len": len_q,
        "sturm_p_len": len_p,
        "pair_leaves": pair_leaves,
        "pair_max_ub": pair_max_ub,
        "short_leaves": short_leaves,
        "short_pruned": short_pruned,
        "short_max_ub": short_max_ub,
        "far_leaves": far_leaves,
        "far_pruned": far_pruned,
        "far_max_ub": far_max_ub,
        "A_sub_int": A_sub_int,
        "P_sh": P_sh,
        "rho0": rho0,
        "rho1": rho1,
        "R_rat": R_rat,
        "u_mid": u_mid,
        "u_half": u_half,
        "L": L,
        "m": m,
    }


# ---------------- 22 Built-In Negative Controls ----------------

def expect_fail(fn, label):
    try:
        fn()
    except VerificationError:
        return True
    fail("negative control FAILED to reject: " + label)


def run_negative_controls(cert, ctx):
    n_passed = 0
    expect_fail(lambda: parse_strict_json(b'{"x": 1.25}'), "NC01_float"); n_passed += 1
    expect_fail(lambda: parse_strict_json(b'{"x": 1e5}'), "NC02_exp"); n_passed += 1
    expect_fail(lambda: parse_strict_json(b'{"a":1,"a":2}'), "NC03_dup"); n_passed += 1
    expect_fail(lambda: parse_strict_json(b'{"a":1} junk'), "NC04_trailing"); n_passed += 1
    expect_fail(lambda: parse_strict_json(b'{"a":"\x01"}'), "NC05_ctrl"); n_passed += 1
    expect_fail(lambda: parse_strict_json(b'{"a":00}'), "NC06_leadzero"); n_passed += 1

    bad = dict(cert); bad["extra_key"] = 1
    expect_fail(lambda: verify_cert_object(bad, False), "NC07_extra_key"); n_passed += 1

    bad = dict(cert); bad["schema_version"] = "wrong_v1"
    expect_fail(lambda: verify_cert_object(bad, False), "NC08_schema"); n_passed += 1

    bad = dict(cert); bad["unconditional"] = False
    expect_fail(lambda: verify_cert_object(bad, False), "NC09_uncond"); n_passed += 1

    bad = dict(cert); bad["sota_reference"] = dict(cert["sota_reference"]); bad["sota_reference"]["competing_open_prs"] = 1
    expect_fail(lambda: verify_cert_object(bad, False), "NC10_sota_pin"); n_passed += 1

    bad = dict(cert); bad["claimed_bound_exact"] = [633175978821, 1000000000000]
    expect_fail(lambda: verify_cert_object(bad, False), "NC11_not_beating_sota"); n_passed += 1

    bad = dict(cert); bad["claimed_bound_exact"] = [630000000, 1000000000]
    expect_fail(lambda: verify_cert_object(bad, False), "NC12_overclaim"); n_passed += 1

    bad = dict(cert); bad["c_laguerre_num"] = list(cert["c_laguerre_num"]); bad["c_laguerre_num"][0] += 1
    expect_fail(lambda: verify_cert_object(bad, False), "NC13_norm"); n_passed += 1

    bad = dict(cert)
    blks = [[list(r) for r in blk] for blk in cert["A_blocks_num"]]
    blks[1][0][1] += 1
    bad["A_blocks_num"] = blks
    expect_fail(lambda: verify_cert_object(bad, False), "NC14_asym"); n_passed += 1

    bad = dict(cert)
    blks = [[list(r) for r in blk] for blk in cert["A_blocks_num"]]
    blks[2][0][0] -= (1 << cert["coeff_den_bits"])
    bad["A_blocks_num"] = blks
    expect_fail(lambda: verify_cert_object(bad, False), "NC15_non_psd"); n_passed += 1

    bad = dict(cert); cn = list(cert["c_laguerre_num"])
    delta = cn[-1] + (1 << (cert["coeff_den_bits"] - 10))
    cn[-1] -= delta; cn[0] -= delta
    bad["c_laguerre_num"] = cn
    expect_fail(lambda: verify_cert_object(bad, False), "NC16_sturm_Q"); n_passed += 1

    P_bad_sh = list(ctx["P_sh"])
    s_psh = sum(P_bad_sh)
    P_bad_sh[1] += (-s_psh if s_psh < 0 else s_psh) + 1
    def check_p_bad():
        if P_bad_sh[0] >= 0 or P_bad_sh[-1] >= 0:
            fail("Layer 2 P_bad positive")
        r_b, _ = sturm_roots_on_pos_ray(P_bad_sh)
        if r_b != 0:
            fail("Layer 2 P_bad has root")
    expect_fail(check_p_bad, "NC17_sturm_P"); n_passed += 1

    bad = dict(cert)
    blks = [[list(r) for r in blk] for blk in cert["A_blocks_num"]]
    blks[0][1][1] += (1 << cert["coeff_den_bits"])
    bad["A_blocks_num"] = blks
    expect_fail(lambda: verify_cert_object(bad, False), "NC18_pair_psd"); n_passed += 1

    A_bad = [[list(r) for r in blk] for blk in ctx["A_sub_int"]]
    A_bad[0][0][0] += ONE
    expect_fail(lambda: verify_layer4_short(ctx["L"], ctx["m"], ctx["rho0"], ctx["rho1"], ctx["u_mid"], ctx["u_half"], A_bad), "NC19_short"); n_passed += 1
    expect_fail(lambda: verify_layer5_far(ctx["L"], ctx["m"], ctx["rho0"], ctx["rho1"], ctx["u_mid"], ctx["u_half"], A_bad), "NC20_far"); n_passed += 1

    expect_fail(lambda: iv_div((ONE, ONE), (-1, 1)), "NC21_div_zero"); n_passed += 1
    expect_fail(lambda: iv_sqrt((-1, ONE)), "NC22_neg_sqrt"); n_passed += 1

    bad = dict(cert)
    blks = [[list(r) for r in blk] for blk in cert["A_blocks_num"]]
    blks[0][1][1] += (1 << 92)
    bad["A_blocks_num"] = blks
    expect_fail(lambda: verify_cert_object(bad, False), "NC23_A_entry_preshift_cap"); n_passed += 1
    return n_passed


def fmt_dec(fr, digits=12):
    neg = fr < 0
    a = -fr if neg else fr
    scale = 10 ** digits
    val = (a.numerator * scale) // a.denominator
    ip = val // scale
    fp = val % scale
    return ("-" if neg else "") + str(ip) + "." + str(fp).zfill(digits)


def main():
    if len(sys.argv) != 2:
        sys.stdout.write("REJECTED: usage: verify_c36a_ub_independent.py <cert.json>\n")
        sys.exit(1)
    try:
        raw = Path(sys.argv[1]).read_bytes()
        cert_sha = sha256_hex(raw)
        cert = parse_strict_json(raw)
        res = verify_cert_object(cert, True)
        n_nc = run_negative_controls(cert, res)
        margin = res["sota_val"] - res["claimed_ub"]
        lines = [
            "WR87_C36A_UB_CERTIFIED",
            "CERT_SHA256=" + cert_sha,
            "SOTA_REF_SHA256=" + EXPECTED_SOTA_SHA256,
            "UNCONDITIONAL=true",
            "GEOMETRY=rho0:9,R_ratio:" + str(res["R_rat"].numerator) + "/" + str(res["R_rat"].denominator) + ",rho1:" + str(res["rho1"].numerator) + "/" + str(res["rho1"].denominator) + ",beta:1/4",
            "BASIS=D2:" + str(cert["D2"]) + ",L:" + str(cert["L"]) + ",m:" + str(cert["m_radial"]) + ",DEN_BITS:" + str(cert["coeff_den_bits"]),
            "EXACT_BOUND_DEC=" + fmt_dec(res["exact_bound"], 12),
            "CLAIMED_BOUND_EXACT=" + str(res["claimed_ub"].numerator) + "/" + str(res["claimed_ub"].denominator),
            "CLAIMED_BOUND_DEC=" + fmt_dec(res["claimed_ub"], 12),
            "SOTA_BOUND_EXACT=" + str(res["sota_val"].numerator) + "/" + str(res["sota_val"].denominator),
            "MARGIN_VS_SOTA_EXACT=" + str(margin.numerator) + "/" + str(margin.denominator),
            "MARGIN_VS_SOTA_DEC=" + fmt_dec(margin, 12),
            "LAYER1_LDLT_BLOCKS=" + str(cert["L"] + 1) + ",MIN_PIVOT_DEC=" + fmt_dec(res["min_pivot"], 12),
            "LAYER2_STURM_Q_ROOTS=0,SEQ=" + str(res["sturm_q_len"]) + ",P_ROOTS=0,SEQ=" + str(res["sturm_p_len"]),
            "LAYER3_PAIR_LEAVES=" + str(res["pair_leaves"]) + ",MAX_UB_INT=" + str(res["pair_max_ub"]),
            "LAYER4_SHORT_LEAVES=" + str(res["short_leaves"]) + ",PRUNED=" + str(res["short_pruned"]) + ",MAX_UB_INT=" + str(res["short_max_ub"]),
            "LAYER5_FAR_LEAVES=" + str(res["far_leaves"]) + ",PRUNED=" + str(res["far_pruned"]) + ",MAX_UB_INT=" + str(res["far_max_ub"]),
            "NEGATIVE_CONTROLS=" + str(n_nc) + "/23",
            "STATUS=PASS",
        ]
        sys.stdout.write("\n".join(lines) + "\n")
    except VerificationError as e:
        sys.stdout.write("REJECTED: " + str(e) + "\n")
        sys.exit(1)
    except Exception as e:
        sys.stdout.write("REJECTED: unexpected error: " + type(e).__name__ + "\n")
        sys.exit(1)


if __name__ == "__main__":
    main()
