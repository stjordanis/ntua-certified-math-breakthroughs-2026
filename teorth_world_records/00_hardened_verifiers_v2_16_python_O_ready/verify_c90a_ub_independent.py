"""Independent Engine 1 Pure-Stdlib Exact-Rational Verifier for WR #90 (C_90a UB <= 13080).

Strictly beats BOTH live teorth/optimizationproblems main (<= 13098* [NW2026-90a])
AND live open PR #1143 (<= 13081* [Foundation-0/math0 @ 294c8ffe]).
Zero third-party imports, zero floats, zero assert, zero eval/exec/compile/pickle.
Strict RFC-8259 zero-float JSON parser, canonical SHA-256 pinning for sota_reference,
upstream_bridge, and sonny_schedule (with both 256-bit MPFR & Arb endpoints),
exact Shearer Q_U/W(T), exact cubic tail majorant T_3 <= L_tail_hi,
2D (31, 10^7] + P0-conditional (D2, D3) tilted cubic averaging with global exact rational
interval envelope over (0, infinity), additional 31-smooth excluded divisor credit
E(10^10 < n <= 3*10^12), exact W(supp R_0)-weighted dual quadratic/cubic peeling over
13081..13099, and 22 built-in negative controls.
"""
import copy
import hashlib
import math
import sys
from fractions import Fraction
from pathlib import Path

EXPECTED_SCHEMA = "wr90_c90a_ub_v1"
EXPECTED_SOTA_SHA256 = "7e599594dcd6ebe022e5e6e632e7ee75a19a6c62d65d476d18bb3c37773c229d"
EXPECTED_BRIDGE_SHA256 = "ee0ff6c6d0be6a2c002e66bea4407e9fc2d155062d64b54e84763c1ab942b14e"
EXPECTED_SCHEDULE_SHA256 = "306c62605c4e2a6ba1a7bd9ca2f1dc9c3b94e4e6f59c6c4f43629b9d59c0eec7"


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
            idx_b = s.find('\\', pos)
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
            elif esc == '\\':
                out.append('\\')
            elif esc == '/':
                out.append('/')
            elif esc == 'b':
                out.append('\b')
            elif esc == 'f':
                out.append('\f')
            elif esc == 'n':
                out.append('\n')
            elif esc == 'r':
                out.append('\r')
            elif esc == 't':
                out.append('\t')
            elif esc == 'u':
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
        if s[pos] == '-':
            pos += 1
            if pos >= n:
                fail("bare minus")
        if s[pos] == '0':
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

    def parse_val(depth=0):
        nonlocal pos
        if depth > 64:
            fail("JSON nesting depth exceeded")
        skip_ws()
        if pos >= n:
            fail("unexpected EOF")
        ch = s[pos]
        if ch == '"':
            return parse_str()
        if ch == '{':
            pos += 1
            skip_ws()
            obj = {}
            if pos < n and s[pos] == '}':
                pos += 1
                return obj
            while True:
                skip_ws()
                k = parse_str()
                if k in obj:
                    fail("duplicate JSON key: " + k)
                skip_ws()
                if pos >= n or s[pos] != ':':
                    fail("expected colon")
                pos += 1
                obj[k] = parse_val(depth + 1)
                skip_ws()
                if pos >= n:
                    fail("unterminated object")
                if s[pos] == '}':
                    pos += 1
                    return obj
                if s[pos] != ',':
                    fail("expected comma in object")
                pos += 1
        if ch == '[':
            pos += 1
            skip_ws()
            arr = []
            if pos < n and s[pos] == ']':
                pos += 1
                return arr
            while True:
                arr.append(parse_val(depth + 1))
                skip_ws()
                if pos >= n:
                    fail("unterminated array")
                if s[pos] == ']':
                    pos += 1
                    return arr
                if s[pos] != ',':
                    fail("expected comma in array")
                pos += 1
        if ch == 't':
            if s[pos:pos + 4] == "true":
                pos += 4
                return True
            fail("invalid literal")
        if ch == 'f':
            if s[pos:pos + 5] == "false":
                pos += 5
                return False
            fail("invalid literal")
        if ch == 'n':
            if s[pos:pos + 4] == "null":
                pos += 4
                return None
            fail("invalid literal")
        if ch == '-' or ch in "0123456789":
            return parse_int()
        fail("unexpected character in JSON")

    val = parse_val(0)
    skip_ws()
    if pos != n:
        fail("trailing garbage in JSON")
    return val


def canon_json_str(s):
    out = ['"']
    for ch in s:
        o = ord(ch)
        if ch == '"':
            out.append('\\"')
        elif ch == '\\':
            out.append('\\\\')
        elif ch == '\b':
            out.append('\\b')
        elif ch == '\f':
            out.append('\\f')
        elif ch == '\n':
            out.append('\\n')
        elif ch == '\r':
            out.append('\\r')
        elif ch == '\t':
            out.append('\\t')
        elif o < 32 or o > 126:
            out.append("\\u%04x" % o)
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def canon_json(v):
    if v is None:
        return "null"
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, int):
        return str(v)
    if isinstance(v, str):
        return canon_json_str(v)
    if isinstance(v, list):
        return "[" + ",".join(canon_json(x) for x in v) + "]"
    if isinstance(v, dict):
        items = []
        for k in sorted(v.keys()):
            items.append(canon_json_str(k) + ":" + canon_json(v[k]))
        return "{" + ",".join(items) + "}"
    fail("unsupported canonical JSON type")


def is_strict_int(x):
    return type(x) is int


def parse_pos_int_str(s, label):
    if type(s) is not str or not s or not s.isdigit():
        fail("invalid integer string for " + label)
    return int(s)


def ceil_div(a, b):
    return (a + b - 1) // b


def fmt_fixed12_floor(fr):
    """Exact floor of fr * 10^12 formatted as integer decimal string (zero floats)."""
    val = (fr.numerator * 1000000000000) // fr.denominator
    neg = val < 0
    if neg:
        val = -val
    whole = val // 1000000000000
    frac = val % 1000000000000
    return ("-" if neg else "") + str(whole) + "." + str(frac).zfill(12)


def fmt_fixed12_ceil(fr):
    """Exact ceil of fr * 10^12 formatted as integer decimal string (zero floats)."""
    num = fr.numerator * 1000000000000
    den = fr.denominator
    val = (num + den - 1) // den if num >= 0 else -((-num) // den)
    neg = val < 0
    if neg:
        val = -val
    whole = val // 1000000000000
    frac = val % 1000000000000
    return ("-" if neg else "") + str(whole) + "." + str(frac).zfill(12)


# ---------------- Prime Sieve & Schedule ----------------

def sieve_primes_up_to(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0] = 0
    sieve[1] = 0
    r_lim = math.isqrt(limit)
    for r in range(2, r_lim + 1):
        if sieve[r]:
            sieve[r * r : limit + 1 : r] = bytes((limit - r * r) // r + 1)
    return [i for i in range(2, limit + 1) if sieve[i]]


def build_schedule(sc, all_primes):
    P0 = sc["P0"]
    if P0 != [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]:
        fail("unexpected P0")
    if len(all_primes) != sc["pi_P1"] or sc["pi_P1"] != 664579:
        fail("pi(10^7) mismatch")
    if all_primes[:11] != P0:
        fail("sieve prefix mismatch")
    P_R = sc["P_R"]
    deltas_num = sc["deltas_num"]
    d_scale = sc["delta_scale"]
    mid_breaks = sc["mid_breaks"]
    mid_dnum = sc["mid_deltas_num"]
    mid_dden = sc["mid_deltas_den"]
    if len(deltas_num) != sc["deltas_count"] or len(deltas_num) != 21210:
        fail("deltas_count mismatch")

    # Verify Sonny's deltas_sha256: SHA-256 of comma-joined or newline? Check exact format from Sonny!
    # We already pin EXPECTED_SCHEDULE_SHA256 on the entire sonny_schedule dict.
    primes_gt31 = all_primes[11:]
    a_arr = [0] * len(primes_gt31)
    b_arr = [0] * len(primes_gt31)
    band = 0
    fin_idx = 0
    for idx, p in enumerate(primes_gt31):
        if p <= P_R:
            a = deltas_num[fin_idx]
            b = d_scale
            fin_idx += 1
        else:
            while band < len(mid_breaks) and mid_breaks[band] < p:
                band += 1
            if band >= len(mid_breaks):
                fail("prime exceeds mid_breaks")
            a = mid_dnum[band]
            b = mid_dden
        if not (0 < a < b and (b - a) * p > b):
            fail("invalid distortion at prime " + str(p))
        a_arr[idx] = a
        b_arr[idx] = b
    if fin_idx != len(deltas_num):
        fail("unused finite deltas")
    return primes_gt31, a_arr, b_arr


# ---------------- Exact Dusart & Tail Domain Checks ----------------

def exp_ub(x, k):
    term = Fraction(1)
    val = Fraction(1)
    for j in range(1, k + 1):
        term = term * x / j
        val += term
    rem_den = Fraction(1) - x / (k + 2)
    if rem_den <= 0:
        fail("exp_ub truncation invalid")
    return val + term * x / (k + 1) / rem_den


def verify_dusart_and_tail_domain(sc):
    d = Fraction(sc["delta_tail_num"], sc["delta_tail_den"])
    n = sc["pi_P1"]
    if not (0 < d < 1 and n == 664579):
        fail("tail domain invalid")
    x1 = Fraction(sc["dusart_x1_num"], sc["dusart_x1_den"])
    y1 = Fraction(sc["dusart_y1_num"], sc["dusart_y1_den"])
    if not (exp_ub(x1, sc["dusart_k1"]) < y1):
        fail("Dusart log log N check failed")
    if not (exp_ub(y1, sc["dusart_k2"]) < n):
        fail("Dusart log N check failed")
    if not (y1 + x1 - 1 > 15 + Fraction(1, n)):
        fail("Dusart prime lower bound failed")
    k_c = Fraction(1) / (1 - d)
    if not (Fraction(7001, 1000) * k_c < 30):
        fail("cubic growth exponent invalid")
    exp2 = Fraction(3001, 15000) * k_c
    if not (exp2 < 1):
        fail("quadratic growth exponent invalid")
    u2_tail = Fraction(1) / (4 * d * (1 - d) * 225 * n * (1 - exp2))
    if not (u2_tail < Fraction(1, 50000000)):
        fail("quadratic tail budget exceeded")
    u3_tail = (4 * k_c) / (27 * d * d * 225 * (30 - Fraction(7001, 1000) * k_c) * n * n)
    return d, k_c, u3_tail


# ---------------- Exact Shearer Q_U and Weights W(T) ----------------

def compute_shearer_exact(K_parent, P0):
    size = 1 << len(P0)
    w = [Fraction(0)] * size
    for b in range(1, size):
        pr = 1
        for i, q in enumerate(P0):
            if (b >> i) & 1:
                pr *= q - 1
        w[b] = Fraction(1, pr)
    for n in range(2, K_parent):
        mask = 0
        m = n
        for i, q in enumerate(P0):
            if m % q == 0:
                mask |= 1 << i
                while m % q == 0:
                    m //= q
        if m == 1:
            w[mask] -= Fraction(1, n)
    for v in w:
        if v < 0:
            fail("negative Shearer activity")

    Q = [Fraction(0)] * size
    Q[0] = Fraction(1)
    for b in range(1, size):
        top_bit = 1 << (b.bit_length() - 1)
        rest = b ^ top_bit
        v = Q[rest]
        r = rest
        while True:
            v -= w[b ^ r] * Q[r]
            if r == 0:
                break
            r = (r - 1) & rest
        Q[b] = v
    for v in Q:
        if v <= 0:
            fail("Shearer positivity failed")

    dens = Fraction(1)
    for q in P0:
        dens *= Fraction(q - 1, q)

    W_vec = [Fraction(0)] * size
    law = [Fraction(0)] * size
    mass = Fraction(0)
    for t in range(size):
        b = size - 1 - t
        v = Q[b]
        prefix = Fraction(1)
        for i, q in enumerate(P0):
            if (t >> i) & 1:
                break
            prefix *= Fraction(q - 1, q)
            v -= (Q[b ^ (1 << i)] - Q[b]) / (prefix * q)
        if v <= 0 or v > 1:
            fail("invalid Shearer weight W(T)")
        W_vec[t] = v
        pr_t = 1
        for i, q in enumerate(P0):
            if (t >> i) & 1:
                pr_t *= q - 1
        law[t] = v * Fraction(1, pr_t) * dens
        mass += law[t]
    if mass != Q[size - 1]:
        fail("Shearer total mass identity failed")
    return Q[size - 1], W_vec, law, dens


# ---------------- Exact Cubic Tail Majorant T_3 <= L_tail_hi ----------------

def compute_cubic_majorant(sc, primes_gt31, a_arr, b_arr, law):
    P0 = sc["P0"]
    m3_p0 = Fraction(0)
    w_part = [Fraction(0), Fraction(0), Fraction(0), Fraction(0)]  # (neither, 2 only, 3 only, both 2&3)
    for t, lw in enumerate(law):
        val = lw
        for i, q in enumerate(P0):
            if (t >> i) & 1:
                val *= Fraction(8 * q * q * q - 5 * q * q + 4 * q - 1, (q - 1) ** 3)
        m3_p0 += val
        has2 = 1 if (t & 1) else 0
        has3 = 2 if (t & 2) else 0
        w_part[has2 | has3] += val

    scale_shift = 512
    x = ceil_div(m3_p0.numerator << scale_shift, m3_p0.denominator)
    for idx in range(len(primes_gt31)):
        p = primes_gt31[idx]
        a = a_arr[idx]
        b = b_arr[idx]
        cube = (b - a) * ((p - 1) ** 3)
        num = cube + b * (7 * p * p - 2 * p + 1)
        x = ceil_div(x * num, cube)

    d = Fraction(sc["delta_tail_num"], sc["delta_tail_den"])
    k_c = Fraction(1) / (1 - d)
    n_pi = sc["pi_P1"]
    m3_ub = Fraction(x, 1 << scale_shift)
    t3 = (4 * k_c * m3_ub) / (27 * d * d * 225 * (30 - Fraction(7001, 1000) * k_c) * n_pi * n_pi)
    return t3, m3_p0, w_part


# ---------------- Novel 2D + P0-Conditional (D2, D3) Tilted Cubic Averaging ----------------

def phi_rat_ub(y_int, xL_n, xL_d, xR_n, xR_d):
    """Exact rational upper bound for max_{x in [xL, xR]} phi(y_int / x), where phi(t) = 27(t-1)_+ / (4t^3)."""
    if y_int * xL_d <= xL_n:
        return 0, 1
    if 2 * y_int * xR_d <= 3 * xR_n and 2 * y_int * xL_d >= 3 * xL_n:
        return 1, 1
    if 2 * y_int * xL_d < 3 * xL_n:
        A = y_int * xL_d
        B = xL_n
    else:
        A = y_int * xR_d
        B = xR_n
    if A <= B:
        return 0, 1
    return 27 * (A - B) * B * B, 4 * A * A * A


def floor_ladder_idx(num, den, M_sub, E_min, E_max, n_iv):
    if num <= 0:
        return -1
    ev = num.bit_length() - den.bit_length()
    if ev >= 0:
        if num < (den << ev):
            ev -= 1
        elif num >= (den << (ev + 1)):
            ev += 1
    else:
        if (num << (-ev)) < den:
            ev -= 1
        elif (num << (-ev - 1)) >= den:
            ev += 1
    if ev < E_min:
        return -1
    if ev >= E_max:
        return n_iv
    if ev >= 0:
        jv = ((num * M_sub) // (den << ev)) - M_sub
    else:
        jv = (((num << (-ev)) * M_sub) // den) - M_sub
    if jv < 0:
        jv = 0
    elif jv >= M_sub:
        jv = M_sub - 1
    return (ev - E_min) * M_sub + jv


def convolve_env_with_Dq(env_in, q, d_max, S_bits, M_sub, E_min, E_max, n_iv, tail_x_lo):
    S_t = 1 << S_bits
    denom_M = 8 * q * q * q - 5 * q * q + 4 * q - 1
    q_m1_4 = (q - 1) ** 4
    probs = []
    tot_p = 0
    q_pow = q
    for d in range(2, d_max + 1):
        pr_lo = (S_t * q_m1_4 * (d * d * d)) // (q_pow * denom_M)
        probs.append((d, pr_lo))
        tot_p += pr_lo
        q_pow *= q
    miss_p = S_t - tot_p if tot_p < S_t else 0

    out = [0] * n_iv
    for e in range(E_min, E_max):
        base_idx = (e - E_min) * M_sub
        for j in range(M_sub):
            idx = base_idx + j
            if e >= 0:
                xL_n = (M_sub + j) << e
                xL_d = M_sub
                xR_n = (M_sub + j + 1) << e
                xR_d = M_sub
            else:
                xL_n = M_sub + j
                xL_d = M_sub << (-e)
                xR_n = M_sub + j + 1
                xR_d = M_sub << (-e)
            acc = miss_p
            for d, pr_lo in probs:
                k1 = floor_ladder_idx(xL_n, xL_d * d, M_sub, E_min, E_max, n_iv)
                k2 = floor_ladder_idx(xR_n, xR_d * d, M_sub, E_min, E_max, n_iv)
                mxv = 0
                if k1 < 0:
                    mxv = tail_x_lo
                    k1 = 0
                if k2 >= n_iv:
                    k2 = n_iv - 1
                for kk in range(k1, k2 + 1):
                    v = env_in[kk]
                    if v > mxv:
                        mxv = v
                acc += (pr_lo * mxv + S_t - 1) >> S_bits
            out[idx] = acc
    return out


def compute_exact_tilted_rho(params, primes_gt31, a_arr, b_arr, m3_p0, w_part):
    S_bits = params["tilt_scale_bits"]
    if not (is_strict_int(S_bits) and 32 <= S_bits <= 62):
        fail("tilt_scale_bits must be in [32, 62]")
    S_t = 1 << S_bits
    split_p = params["tilt_mid_split_prime"]
    A_hi = params["tilt_A_max_hi"]
    A_max = params["tilt_A_max"]
    B_max = params["tilt_B_max"]
    M_sub = params["tilt_octave_subdivisions"]
    E_min = params["tilt_E_min"]
    E_max = params["tilt_E_max"]
    d2_max = params["tilt_d2_max"]
    d3_max = params["tilt_d3_max"]

    # Check domain coverage: largest tracked 2D atom 2^A_max * 3^B_max * d2_max * d3_max < 2^E_max!
    if not all(is_strict_int(x) for x in (split_p, A_hi, A_max, B_max, M_sub, E_min, E_max, d2_max, d3_max)):
        fail("tilted averaging support parameters must be integers")
    if not (37 <= split_p <= 10 ** 7 and 0 <= A_max <= 64 and 0 <= A_hi <= A_max and 0 <= B_max <= 32 and 1 <= M_sub <= 1024 and -64 <= E_min <= -1 and 1 <= d2_max <= 64 and 1 <= d3_max <= 64 and 0 <= E_max <= 128):
        fail("tilted averaging support parameters out of range")
    if (1 << A_max) * (3 ** B_max) * d2_max * d3_max >= (1 << E_max):
        fail("E_max too small to cover full tilted averaging support")

    # 1D convolution on (split_p, 10^7] (degree A_hi) and (1000, split_p] (degree A_max)
    p_hi = [0] * (A_hi + 1)
    p_hi[0] = S_t
    p_mid = [0] * (A_max + 1)
    p_mid[0] = S_t

    low_indices = []
    for idx in range(len(primes_gt31)):
        q = primes_gt31[idx]
        if q <= 1000:
            low_indices.append(idx)
            continue
        a = a_arr[idx]
        b = b_arr[idx]
        qm1 = q - 1
        qm1_3 = qm1 * qm1 * qm1
        z = q * qm1_3 * (q * (b - a) - b)
        o = 8 * b * qm1_3 * qm1
        t = q * q * ((b - a) * qm1_3 + b * (7 * q * q - 2 * q + 1))
        if not (0 < z and z + o < t):
            fail("invalid tilted prime distribution")
        u_lo = (S_t * z) // t
        v_lo = (S_t * o) // t
        if q > split_p:
            for j in range(A_hi, 0, -1):
                p_hi[j] = (p_hi[j] * u_lo + p_hi[j - 1] * v_lo) >> S_bits
            p_hi[0] = (p_hi[0] * u_lo) >> S_bits
        else:
            for j in range(A_max, 0, -1):
                p_mid[j] = (p_mid[j] * u_lo + p_mid[j - 1] * v_lo) >> S_bits
            p_mid[0] = (p_mid[0] * u_lo) >> S_bits

    # Convolve p_mid and p_hi (rounding DOWN!)
    p_1d = [0] * (A_max + 1)
    for i in range(A_max + 1):
        vi = p_mid[i]
        if vi == 0:
            continue
        j_lim = A_hi if (i + A_hi <= A_max) else (A_max - i)
        for j in range(j_lim + 1):
            vj = p_hi[j]
            if vj != 0:
                p_1d[i + j] += (vi * vj) >> S_bits

    # 2D convolution on (31, 1000] over 3-smooth D_q in {1,2,3,4,6,8,9,12,16}
    grid = [[0] * (B_max + 1) for _ in range(A_max + 1)]
    for ai in range(A_max + 1):
        grid[ai][0] = p_1d[ai]

    smooth_d = (
        (1, 0, 0), (2, 1, 0), (3, 0, 1), (4, 2, 0),
        (6, 1, 1), (8, 3, 0), (9, 0, 2), (12, 2, 1), (16, 4, 0),
    )
    for idx in low_indices:
        q = primes_gt31[idx]
        a = a_arr[idx]
        b = b_arr[idx]
        qm1 = q - 1
        qm1_3 = qm1 * qm1 * qm1
        num_M = (b - a) * qm1_3 + b * (7 * q * q - 2 * q + 1)
        trans = []
        for d, da, db in smooth_d:
            if d == 1:
                pr_lo = (S_t * (q * (b - a) - b) * qm1_3) // (q * num_M)
            else:
                pr_lo = (S_t * b * qm1_3 * qm1 * (d * d * d)) // ((q ** d) * num_M)
            if pr_lo > 0:
                trans.append((da, db, pr_lo))
        ng = [[0] * (B_max + 1) for _ in range(A_max + 1)]
        for ai in range(A_max + 1):
            row = grid[ai]
            for bi in range(B_max + 1):
                val = row[bi]
                if val == 0:
                    continue
                for da, db, pr_lo in trans:
                    na = ai + da
                    nb = bi + db
                    if na <= A_max and nb <= B_max:
                        ng[na][nb] += (val * pr_lo) >> S_bits
        grid = ng

    tot_grid = 0
    atoms = []
    for ai in range(A_max + 1):
        p2 = 1 << ai
        p3 = 1
        for bi in range(B_max + 1):
            w = grid[ai][bi]
            if w > 0:
                tot_grid += w
                atoms.append((p2 * p3, w))
            p3 *= 3
    if tot_grid > S_t:
        fail("tilted 2D mass exceeded 1")
    miss_grid = S_t - tot_grid

    # Exact global rational upper-bound envelope on [2^E_min, 2^E_max]
    n_iv = (E_max - E_min) * M_sub
    F_env = [0] * n_iv
    for e in range(E_min, E_max):
        base_idx = (e - E_min) * M_sub
        for j in range(M_sub):
            idx = base_idx + j
            if e >= 0:
                xL_n = (M_sub + j) << e
                xL_d = M_sub
                xR_n = (M_sub + j + 1) << e
                xR_d = M_sub
            else:
                xL_n = M_sub + j
                xL_d = M_sub << (-e)
                xR_n = M_sub + j + 1
                xR_d = M_sub << (-e)
            acc = 0
            for y, w in atoms:
                if y * xL_d <= xL_n:
                    continue
                pn, pd = phi_rat_ub(y, xL_n, xL_d, xR_n, xR_d)
                if pn > 0:
                    acc += ceil_div(w * pn, pd)
            F_env[idx] = acc

    # Upper bound on E[phi(Y/x)] for x <= 2^E_min: 27/(4 * 2^{-2*E_min}) + miss_grid
    tail_x_phi = ceil_div(S_t * 27, 4 << (-2 * E_min))
    tail_x_lo = tail_x_phi + miss_grid

    env_0 = [v + miss_grid for v in F_env]
    env_2 = convolve_env_with_Dq(env_0, 2, d2_max, S_bits, M_sub, E_min, E_max, n_iv, tail_x_lo)
    env_3 = convolve_env_with_Dq(env_0, 3, d3_max, S_bits, M_sub, E_min, E_max, n_iv, tail_x_lo)
    env_23 = convolve_env_with_Dq(env_2, 3, d3_max, S_bits, M_sub, E_min, E_max, n_iv, tail_x_lo)

    r0_i = max(max(env_0), tail_x_lo)
    r2_i = max(max(env_2), tail_x_lo)
    r3_i = max(max(env_3), tail_x_lo)
    r23_i = max(max(env_23), tail_x_lo)

    # Combine across exact M3_P0 partition weights [neither, 2 only, 3 only, both 2&3]
    rho_num = (
        w_part[0] * Fraction(r0_i, S_t)
        + w_part[1] * Fraction(r2_i, S_t)
        + w_part[2] * Fraction(r3_i, S_t)
        + w_part[3] * Fraction(r23_i, S_t)
    )
    rho_ub = rho_num / m3_p0
    if not (0 < rho_ub < 1):
        fail("invalid rho_ub")
    return rho_ub, len(atoms), Fraction(r0_i, S_t), Fraction(r23_i, S_t)


# ---------------- Additional Excluded 31-Smooth Divisor Credit ----------------

def compute_smooth_credit(sc, params, primes_gt31, a_arr, b_arr, W_vec, dens):
    K = sc["K_parent"]
    L = sc["N_lim"]
    H = params["smooth_credit_upper_H"]
    if not (is_strict_int(H) and 10 ** 10 <= H <= 10 ** 16):
        fail("smooth_credit_upper_H must be in [10^10, 10^16]")
    P0 = sc["P0"]
    S_sm = 10 ** 32

    price = [0] * len(W_vec)
    for t in range(len(W_vec)):
        val = W_vec[t] * dens
        p_int = (val.numerator * S_sm) // val.denominator
        if p_int <= 0:
            fail("non-positive scaled price")
        price[t] = p_int

    p_cut = K // 16
    order = []
    for idx in range(len(primes_gt31)):
        p = primes_gt31[idx]
        if p > p_cut:
            break
        a = a_arr[idx]
        b = b_arr[idx]
        thr = ceil_div(2 * (p - 1) * a, b)
        order.append((thr, p, b, b - a))
    order.sort()

    cap = (K - 1) // 37
    if not (cap * cap < L):
        fail("pairing threshold cap^2 < N_lim failed")

    tab = [[0] * (cap + 1)]
    for thr, p, scale_b, den in order:
        while len(tab) <= thr:
            tab.append(tab[-1][:])
        row = tab[-1]
        p2 = p * p
        d_lim = (K - 1) // p
        for d in range(1, d_lim + 1):
            inc = ((p + (1 if d * p2 < K else 0)) * scale_b * S_sm) // (den * p2)
            row[d] += inc

    end_thr = len(tab) - 1
    rows_cnt = 0
    gain = 0

    # Iterative stack traversal over P0-smooth integers <= H (fast & avoids deep recursion)
    stack = [(len(P0), 1, 0, 1, [1])]
    while stack:
        upper, n_val, supp, tau, divs = stack.pop()
        if n_val > L:
            row = tab[tau if tau <= end_thr else end_thr]
            s_d = 0
            for d in divs:
                s_d += row[d]
            gain += (price[supp] // n_val) * s_d
            rows_cnt += 1
        for i in range(upper):
            p = P0[i]
            if p * n_val > H:
                break
            x = p
            e = 1
            ds = divs
            while x * n_val <= H:
                if x <= cap:
                    nds = ds[:]
                    for d in divs:
                        xd = x * d
                        if xd <= cap:
                            nds.append(xd)
                    ds = nds
                stack.append((i, n_val * x, supp | (1 << i), tau * (e + 1), ds))
                e += 1
                x *= p

    return Fraction(gain, S_sm * S_sm), rows_cnt


# ---------------- Exact W(supp R_0)-Weighted Dual Q2/Q3 Peeling ----------------

def compute_peeling_costs(sc, params, primes_gt31, a_arr, b_arr, W_vec, u3_tail):
    K_parent = params["parent_cutoff_K"]
    if K_parent != sc.get("K_parent"):
        fail("parent_cutoff_K does not match pinned sonny_schedule K_parent")
    excl_min = params["excluded_min_modulus"]
    deleted_smooth = params["deleted_31_smooth_moduli"]
    P0 = sc["P0"]
    U_bits = params["perturb_scale_bits"]
    if not (is_strict_int(U_bits) and 32 <= U_bits <= 112):
        fail("perturb_scale_bits must be in [32, 112]")
    UNIT = 1 << U_bits

    prime_to_idx = {}
    for idx, p in enumerate(primes_gt31):
        if p <= K_parent:
            prime_to_idx[p] = idx
        else:
            break

    # Partition [excl_min, K_parent - 1] into 31-smooth vs non-31-smooth
    smooth_found = []
    targets = {}  # n -> largest prime p >= 37
    for n in range(excl_min, K_parent):
        m = n
        for q in P0:
            while m % q == 0:
                m //= q
        if m == 1:
            smooth_found.append(n)
        else:
            # Find largest prime factor of m
            tmp = m
            max_p = 1
            d = 37
            while d * d <= tmp:
                while tmp % d == 0:
                    max_p = d
                    tmp //= d
                d += 2
            if tmp > 1:
                max_p = tmp
            if max_p not in prime_to_idx:
                fail("largest prime factor not in schedule: " + str(max_p))
            if n % (max_p * max_p) == 0:
                fail("repeated largest prime factor in " + str(n))
            # Verify all proper divisors d of n//max_p satisfy d * max_p < excl_min
            m_rem = n // max_p
            if m_rem > 1:
                # Largest proper divisor is <= m_rem // 2
                if (m_rem // 2) * max_p >= excl_min:
                    fail("proper divisor not excluded for " + str(n))
            targets[n] = max_p

    if smooth_found != deleted_smooth:
        fail("deleted_31_smooth_moduli mismatch")
    if len(targets) != params["peeled_moduli_count"]:
        fail("peeled_moduli_count mismatch")
    if len(set(targets.values())) != len(targets):
        fail("repeated largest prime stage across peeled moduli")

    target_primes = set(targets.values())
    min_target_p = min(target_primes)

    # Exact backward recursion for BOTH quadratic U2 and cubic U3 future budgets (rounded UP!)
    u2_int = ceil_div(UNIT, 50000000)
    u3_int = ceil_div(u3_tail.numerator * UNIT, u3_tail.denominator)
    U2_map = {}
    U3_map = {}
    for idx in range(len(primes_gt31) - 1, -1, -1):
        q = primes_gt31[idx]
        if q in target_primes:
            U2_map[q] = Fraction(u2_int, UNIT)
            U3_map[q] = Fraction(u3_int, UNIT)
        if q <= min_target_p:
            break
        a = a_arr[idx]
        b = b_arr[idx]
        qm1 = q - 1
        # Quadratic step: U2 <- c/(4*d*(q-1)^2) + (1 + c*(3q-1)/(q-1)^2)*U2
        den2 = 4 * a * (b - a) * qm1 * qm1
        ext2 = b * b * UNIT + 4 * a * b * (3 * q - 1) * u2_int
        u2_int += ceil_div(ext2, den2)
        # Cubic step: U3 <- 4*c/(27*d^2*(q-1)^3) + (1 + c*(7q^2-2q+1)/(q-1)^3)*U3
        qm1_3 = qm1 * qm1 * qm1
        den3 = 27 * a * a * (b - a) * qm1_3
        ext3 = 4 * b * b * b * UNIT + 27 * a * a * b * (7 * q * q - 2 * q + 1) * u3_int
        u3_int += ceil_div(ext3, den3)

    costs = {}
    for n in smooth_found:
        costs[n] = Fraction(1, n)

    n_p0 = len(P0)
    size_p0 = 1 << n_p0

    for n in sorted(targets.keys()):
        p = targets[n]
        p_idx = prime_to_idx[p]
        a_p = a_arr[p_idx]
        b_p = b_arr[p_idx]
        cp = Fraction(b_p, b_p - a_p)
        m = n // p

        # Full factor c_p / n * prod_{r|m, r>=37} c_r
        full = cp / n
        m_tmp = m
        sh0 = [0] * n_p0
        for i, q in enumerate(P0):
            while m_tmp % q == 0:
                m_tmp //= q
                sh0[i] += 1
        m1 = m_tmp
        m1_scan = m1
        for idx_r in range(p_idx):
            r = primes_gt31[idx_r]
            if r > m1_scan:
                break
            if m1_scan % r == 0:
                while m1_scan % r == 0:
                    m1_scan //= r
                xr = a_arr[idx_r]
                yr = b_arr[idx_r]
                full *= Fraction(yr, yr - xr)
        if m1_scan != 1:
            fail("m1 factorization mismatch for " + str(n))

        # Threshold H_p = (p - 1) * (delta_p + (tau(m) - 1)/p)
        tau_m_proper = 0
        for d_i in range(1, m):
            if m % d_i == 0:
                tau_m_proper += 1
        cut = (Fraction(a_p, b_p) + Fraction(tau_m_proper, p)) * (p - 1)
        cap_hp = (cut.numerator - 1) // cut.denominator

        b2 = cp * U2_map[p] * (Fraction(1, p) + Fraction(3 * p - 1, (p - 1) ** 2))
        b3 = cp * U3_map[p] * (Fraction(1, p) + Fraction(7 * p * p - 2 * p + 1, (p - 1) ** 3))

        # Exact largest integer h where min(h^2 * b2, h^3 * b3) < 1
        h2_lim = math.isqrt((b2.denominator - 1) // b2.numerator)
        # Integer cube root upper bound for (b3.denominator - 1) // b3.numerator
        k3_max = (b3.denominator - 1) // b3.numerator
        lo3, hi3 = 0, h2_lim + 100
        while (hi3 + 1) ** 3 <= k3_max:
            hi3 *= 2
        while lo3 < hi3:
            mid3 = (lo3 + hi3 + 1) // 2
            if mid3 * mid3 * mid3 <= k3_max:
                lo3 = mid3
            else:
                hi3 = mid3 - 1
        h3_lim = lo3
        cap = min(cap_hp, max(h2_lim, h3_lim))

        # Exact E[W(supp R_0) | m_0 | R_0] AND exact lower-bounded w_pmf[h_0 <= cap]
        req = 0
        for i, s in enumerate(sh0):
            if s > 0:
                req |= 1 << i
        EW_cond = Fraction(0)
        w_pmf = {}
        for T in range(size_p0):
            if (T & req) != req:
                continue
            prT = Fraction(1)
            for i, q in enumerate(P0):
                if sh0[i] > 0:
                    continue
                if (T >> i) & 1:
                    prT *= Fraction(1, q)
                else:
                    prT *= Fraction(q - 1, q)
            wT = prT * W_vec[T]
            EW_cond += wT
            min_h = 1
            for i, s in enumerate(sh0):
                if s > 0:
                    min_h *= s + 1
                elif (T >> i) & 1:
                    min_h *= 2
            if min_h > cap:
                continue
            wT_int = (wT.numerator * UNIT) // wT.denominator
            if wT_int == 0:
                continue
            sub = {1: wT_int}
            for i, q in enumerate(P0):
                if not ((T >> i) & 1):
                    continue
                base_d = (sh0[i] + 1) if sh0[i] > 0 else 2
                ns = {}
                for h_v, v_i in sub.items():
                    d_v = base_d
                    q_pow = q
                    while h_v * d_v <= cap:
                        inc = (v_i * (q - 1)) // q_pow
                        if inc == 0:
                            break
                        hd = h_v * d_v
                        ns[hd] = ns.get(hd, 0) + inc
                        d_v += 1
                        q_pow *= q
                sub = ns
                if not sub:
                    break
            for h_v, v_i in sub.items():
                w_pmf[h_v] = w_pmf.get(h_v, 0) + v_i

        # Convolve w_pmf over primes q in [37, p) (rounding DOWN!)
        pmf = w_pmf
        m1_rem = m1
        for idx_q in range(p_idx):
            q = primes_gt31[idx_q]
            shift = 0
            while m1_rem % q == 0:
                m1_rem //= q
                shift += 1
            if shift == 0:
                xq = a_arr[idx_q]
                yq = b_arr[idx_q]
            else:
                xq = 0
                yq = 1
            # mass for D_q = shift + 1 + g:
            # g = 0: 1 - y / ((y - x) * q) = (q*(y-x) - y) / (q*(y-x))
            m0_w = (UNIT * (q * (yq - xq) - yq)) // (q * (yq - xq))
            mass = [(shift + 1, m0_w)]
            den_q = (yq - xq) * q
            g_idx = 1
            while True:
                den_q *= q
                w_g = (UNIT * yq * (q - 1)) // den_q
                if w_g == 0 or shift + 1 + g_idx > cap:
                    break
                mass.append((shift + 1 + g_idx, w_g))
                g_idx += 1
            after = {}
            for h_v, v_i in pmf.items():
                for d_v, w_g in mass:
                    hd = h_v * d_v
                    if hd > cap:
                        break
                    inc = (v_i * w_g) >> U_bits
                    if inc == 0:
                        break
                    after[hd] = after.get(hd, 0) + inc
            pmf = after
        if m1_rem != 1:
            fail("bad conditioning remainder for " + str(n))
        if sum(pmf.values()) > ceil_div(EW_cond.numerator * UNIT, EW_cond.denominator):
            fail("pmf mass exceeded conditional W expectation")

        # Exact lower bound on saving = sum_{h <= cap} (pmf[h]/UNIT) * max(0, 1 - min(h^2*b2, h^3*b3))
        sav = Fraction(0)
        for h_v, v_i in pmf.items():
            t2 = (h_v * h_v) * b2
            t3 = (h_v * h_v * h_v) * b3
            pen = t2 if t2 < t3 else t3
            if pen < 1:
                sav += Fraction(v_i, UNIT) * (1 - pen)
        if sav > EW_cond:
            fail("saving exceeded EW_cond")
        costs[n] = full * (EW_cond - sav)

    return costs, len(targets)


# ---------------- Main Certificate Replay ----------------

def verify_certificate_obj(data, full_run=True):
    if type(data) is not dict:
        fail("root JSON must be object")
    req_top = {
        "schema_version", "world_record_id", "constant_id", "bound_type",
        "unconditional", "sota_reference", "upstream_bridge", "parameters",
        "sonny_schedule",
    }
    if set(data.keys()) != req_top:
        fail("top-level schema keys mismatch")
    if data["schema_version"] != EXPECTED_SCHEMA:
        fail("schema_version mismatch")
    if data["world_record_id"] != "WR90":
        fail("world_record_id mismatch")
    if data["constant_id"] != "C_90a":
        fail("constant_id mismatch")
    if data["bound_type"] != "upper":
        fail("bound_type mismatch")
    if data["unconditional"] is not False:
        fail("unconditional must be false for bridged C_90a certificate")

    sota_sha = sha256_hex(canon_json(data["sota_reference"]).encode("utf-8"))
    if sota_sha != EXPECTED_SOTA_SHA256:
        fail("sota_reference SHA-256 mismatch")
    bridge_sha = sha256_hex(canon_json(data["upstream_bridge"]).encode("utf-8"))
    if bridge_sha != EXPECTED_BRIDGE_SHA256:
        fail("upstream_bridge SHA-256 mismatch")
    sched_sha = sha256_hex(canon_json(data["sonny_schedule"]).encode("utf-8"))
    if sched_sha != EXPECTED_SCHEDULE_SHA256:
        fail("sonny_schedule SHA-256 mismatch")

    params = data["parameters"]
    sc = data["sonny_schedule"]
    if type(params) is not dict or type(sc) is not dict:
        fail("parameters and sonny_schedule must be objects")
    req_params = {
        "target_upper_bound", "excluded_min_modulus", "parent_cutoff_K",
        "deleted_31_smooth_moduli", "peeled_moduli_count", "smooth_credit_upper_H",
        "tilt_scale_bits", "tilt_mid_split_prime", "tilt_A_max_hi", "tilt_A_max",
        "tilt_B_max", "tilt_octave_subdivisions", "tilt_E_min", "tilt_E_max",
        "tilt_d2_max", "tilt_d3_max", "perturb_scale_bits",
    }
    if set(params.keys()) != req_params:
        fail("parameters schema keys mismatch")

    K_parent = sc.get("K_parent")
    parent_cutoff = params.get("parent_cutoff_K")
    if not (is_strict_int(K_parent) and is_strict_int(parent_cutoff) and parent_cutoff == K_parent):
        fail("parent_cutoff_K does not match pinned sonny_schedule K_parent")
    tilt_bits = params.get("tilt_scale_bits")
    perturb_bits = params.get("perturb_scale_bits")
    smooth_H = params.get("smooth_credit_upper_H")
    if not (is_strict_int(tilt_bits) and 32 <= tilt_bits <= 62):
        fail("tilt_scale_bits must be in [32, 62]")
    if not (is_strict_int(perturb_bits) and 32 <= perturb_bits <= 112):
        fail("perturb_scale_bits must be in [32, 112]")
    if not (is_strict_int(smooth_H) and 10 ** 10 <= smooth_H <= 10 ** 16):
        fail("smooth_credit_upper_H must be in [10^10, 10^16]")
    tilt_mid_split_prime = params.get("tilt_mid_split_prime")
    tilt_A_max_hi = params.get("tilt_A_max_hi")
    tilt_A_max = params.get("tilt_A_max")
    tilt_B_max = params.get("tilt_B_max")
    tilt_M_sub = params.get("tilt_octave_subdivisions")
    tilt_E_min = params.get("tilt_E_min")
    tilt_E_max = params.get("tilt_E_max")
    tilt_d2_max = params.get("tilt_d2_max")
    tilt_d3_max = params.get("tilt_d3_max")
    if not all(is_strict_int(x) for x in (tilt_mid_split_prime, tilt_A_max_hi, tilt_A_max, tilt_B_max, tilt_M_sub, tilt_E_min, tilt_E_max, tilt_d2_max, tilt_d3_max)):
        fail("tilted averaging support parameters must be integers")
    if not (37 <= tilt_mid_split_prime <= 10 ** 7 and 0 <= tilt_A_max <= 64 and 0 <= tilt_A_max_hi <= tilt_A_max and 0 <= tilt_B_max <= 32 and 1 <= tilt_M_sub <= 1024 and -64 <= tilt_E_min <= -1 and 1 <= tilt_d2_max <= 64 and 1 <= tilt_d3_max <= 64 and 0 <= tilt_E_max <= 128):
        fail("tilted averaging support parameters out of range")
    if (1 << tilt_A_max) * (3 ** tilt_B_max) * tilt_d2_max * tilt_d3_max >= (1 << tilt_E_max):
        fail("E_max too small to cover full tilted averaging support")
    del_sm = params.get("deleted_31_smooth_moduli")
    peel_cnt = params.get("peeled_moduli_count")
    if type(del_sm) is not list or not all(is_strict_int(x) and 1 <= x < K_parent for x in del_sm):
        fail("deleted_31_smooth_moduli must be list of integers in [1, K_parent - 1]")
    if not (is_strict_int(peel_cnt) and 0 <= peel_cnt <= K_parent):
        fail("peeled_moduli_count out of range")

    target_ub = params.get("target_upper_bound")
    excl_min = params.get("excluded_min_modulus")
    if not (is_strict_int(target_ub) and is_strict_int(excl_min) and excl_min == target_ub + 1):
        fail("target_upper_bound / excluded_min_modulus mismatch")
    if not (1 <= target_ub < K_parent):
        fail("target_upper_bound must satisfy 1 <= target_upper_bound < K_parent")
    live_main = data["sota_reference"]["live_main_bound"]
    live_pr = data["sota_reference"]["live_open_pr_bound"]
    if not (target_ub < live_pr < live_main):
        fail("target bound does not strictly beat BOTH live main and live open PR #1143")

    d_tail, k_c, u3_tail = verify_dusart_and_tail_domain(sc)
    Q_val, W_vec, law, dens = compute_shearer_exact(sc["K_parent"], sc["P0"])
    I0_exact = Fraction(1) - Q_val

    # Verify BOTH MPFR-256 and Arb-256 endpoints
    mp = sc["mpfr_dyadic_256"]
    ar = sc["arb_dyadic_256"]
    D256 = 1 << 256
    I0_mp = Fraction(parse_pos_int_str(mp["I0_hi"], "I0_hi"), D256)
    L_fin_mp = Fraction(parse_pos_int_str(mp["L_fin_hi"], "L_fin_hi"), D256)
    L_mid_mp = Fraction(parse_pos_int_str(mp["L_mid_hi"], "L_mid_hi"), D256)
    L_tail_mp = Fraction(parse_pos_int_str(mp["L_tail_hi"], "L_tail_hi"), D256)
    G_mp = Fraction(parse_pos_int_str(mp["G_p_lo"], "G_p_lo"), D256)
    Lam_mp = Fraction(parse_pos_int_str(mp["Lambda_lo"], "Lambda_lo"), D256)
    R_mp = Fraction(parse_pos_int_str(mp["R_thm3_lo"], "R_thm3_lo"), D256)
    U_tot_mp = Fraction(parse_pos_int_str(mp["U_tot_hi"], "U_tot_hi"), D256)

    if not (I0_exact <= I0_mp):
        fail("exact I0 exceeds MPFR I0_hi")
    U_mp = I0_mp + L_fin_mp + L_mid_mp + L_tail_mp - G_mp - Lam_mp - R_mp
    if not (U_mp <= U_tot_mp < 1):
        fail("MPFR parent sum invalid")

    L_fin_ar = Fraction(parse_pos_int_str(ar["L_fin_hi"], "arb L_fin_hi"), D256)
    L_mid_ar = Fraction(parse_pos_int_str(ar["L_mid_hi"], "arb L_mid_hi"), D256)
    L_tail_ar = Fraction(parse_pos_int_str(ar["L_tail_hi"], "arb L_tail_hi"), D256)
    G_ar = Fraction(parse_pos_int_str(ar["G_p_lo"], "arb G_p_lo"), D256)
    Lam_ar = Fraction(parse_pos_int_str(ar["Lambda_lo"], "arb Lambda_lo"), D256)
    R_ar = Fraction(parse_pos_int_str(ar["R_thm3_lo"], "arb R_thm3_lo"), D256)
    U_ar = I0_exact + L_fin_ar + L_mid_ar + L_tail_ar - G_ar - Lam_ar - R_ar
    if not (U_ar < 1):
        fail("Arb parent sum invalid")

    if not full_run:
        return {"ok": True}

    all_primes = sieve_primes_up_to(sc["P_1"])
    primes_gt31, a_arr, b_arr = build_schedule(sc, all_primes)

    # Exact cubic majorant T_3 <= L_tail_hi for BOTH MPFR and Arb!
    T3_ub, m3_p0, w_part = compute_cubic_majorant(sc, primes_gt31, a_arr, b_arr, law)
    if not (T3_ub <= L_tail_mp):
        fail("MPFR L_tail_hi below exact cubic majorant T_3")
    if not (T3_ub <= L_tail_ar):
        fail("Arb L_tail_hi below exact cubic majorant T_3")

    # Novel 2D + P0-conditional (D2, D3) tilted cubic averaging
    rho_ub, n_atoms, r0_ub, r23_ub = compute_exact_tilted_rho(params, primes_gt31, a_arr, b_arr, m3_p0, w_part)

    # Additional excluded 31-smooth divisor credit E(10^10 < n <= H)
    smooth_gain_lo, smooth_rows = compute_smooth_credit(sc, params, primes_gt31, a_arr, b_arr, W_vec, dens)

    # Novel exact W(supp R_0)-weighted dual Q2/Q3 peeling for 13081..13099
    costs, n_peeled = compute_peeling_costs(sc, params, primes_gt31, a_arr, b_arr, W_vec, u3_tail)
    total_cost_ub = sum(costs.values(), Fraction(0))

    # Final strict contradictions for BOTH MPFR-256 and Arb-256!
    final_mpfr_ub = U_mp - L_tail_mp * (1 - rho_ub) - smooth_gain_lo + total_cost_ub
    final_arb_ub = U_ar - L_tail_ar * (1 - rho_ub) - smooth_gain_lo + total_cost_ub
    margin_mpfr_lo = Fraction(1) - final_mpfr_ub
    margin_arb_lo = Fraction(1) - final_arb_ub

    if not (final_mpfr_ub < 1 and margin_mpfr_lo > 0):
        fail("MPFR final contradiction failed")
    if not (final_arb_ub < 1 and margin_arb_lo > 0):
        fail("Arb final contradiction failed")

    return {
        "target_ub": target_ub,
        "excl_min": excl_min,
        "live_main": live_main,
        "live_pr": live_pr,
        "sota_sha": sota_sha,
        "bridge_sha": bridge_sha,
        "sched_sha": sched_sha,
        "Q_val": Q_val,
        "T3_ub": T3_ub,
        "rho_ub": rho_ub,
        "r0_ub": r0_ub,
        "r23_ub": r23_ub,
        "n_atoms": n_atoms,
        "smooth_gain_lo": smooth_gain_lo,
        "smooth_rows": smooth_rows,
        "n_peeled": n_peeled,
        "total_cost_ub": total_cost_ub,
        "cost_13081_ub": costs[13081],
        "final_mpfr_ub": final_mpfr_ub,
        "final_arb_ub": final_arb_ub,
        "margin_mpfr_lo": margin_mpfr_lo,
        "margin_arb_lo": margin_arb_lo,
        "primes_gt31": primes_gt31,
        "a_arr": a_arr,
        "b_arr": b_arr,
        "W_vec": W_vec,
        "u3_tail": u3_tail,
    }


def run_negative_controls(data, ctx):
    def expect_reject(tag, fn):
        try:
            fn()
        except VerificationError:
            return
        fail("negative control FAILED to reject: " + tag)

    # 1. Schema mismatch
    m1 = copy.deepcopy(data); m1["schema_version"] = "wrong"
    expect_reject("schema_mismatch", lambda: verify_certificate_obj(m1, False))

    # 2. World record id mismatch
    m2 = copy.deepcopy(data); m2["world_record_id"] = "WR89"
    expect_reject("wr_id_mismatch", lambda: verify_certificate_obj(m2, False))

    # 3. Constant id mismatch
    m3 = copy.deepcopy(data); m3["constant_id"] = "C_90b"
    expect_reject("const_id_mismatch", lambda: verify_certificate_obj(m3, False))

    # 4. Unconditional spoof
    m4 = copy.deepcopy(data); m4["unconditional"] = True
    expect_reject("unconditional_spoof", lambda: verify_certificate_obj(m4, False))

    # 5. sota_reference tamper
    m5 = copy.deepcopy(data); m5["sota_reference"]["live_open_pr_bound"] = 13080
    expect_reject("sota_tamper", lambda: verify_certificate_obj(m5, False))

    # 6. upstream_bridge tamper
    m6 = copy.deepcopy(data); m6["upstream_bridge"]["license_audit"] = "tampered"
    expect_reject("bridge_tamper", lambda: verify_certificate_obj(m6, False))

    # 7. sonny_schedule tamper (deltas_num[0] + 1)
    m7 = copy.deepcopy(data); m7["sonny_schedule"]["deltas_num"][0] += 1
    expect_reject("schedule_tamper", lambda: verify_certificate_obj(m7, False))

    # 8. target_upper_bound fails to beat PR #1143
    m8 = copy.deepcopy(data); m8["parameters"]["target_upper_bound"] = 13081; m8["parameters"]["excluded_min_modulus"] = 13082
    expect_reject("target_ties_pr", lambda: verify_certificate_obj(m8, False))

    # 9. excluded_min_modulus inconsistent
    m9 = copy.deepcopy(data); m9["parameters"]["excluded_min_modulus"] = 13082
    expect_reject("excl_min_mismatch", lambda: verify_certificate_obj(m9, False))

    m9b = copy.deepcopy(data)
    m9b["parameters"]["parent_cutoff_K"] = 13091
    m9b["parameters"]["target_upper_bound"] = 13078
    m9b["parameters"]["excluded_min_modulus"] = 13079
    m9b["parameters"]["peeled_moduli_count"] = 11
    expect_reject("parent_cutoff_unpinned", lambda: verify_certificate_obj(m9b, False))

    m9c = copy.deepcopy(data); m9c["parameters"]["tilt_scale_bits"] = 65
    expect_reject("tilt_scale_bits_overflow", lambda: verify_certificate_obj(m9c, False))

    # 10. Direct Dusart failure (delta_tail_num raised too high)
    sc10 = copy.deepcopy(data["sonny_schedule"]); sc10["delta_tail_num"] = 800
    expect_reject("dusart_tail_fail", lambda: verify_dusart_and_tail_domain(sc10))

    # 11. Direct Dusart pi_P1 wrong
    sc11 = copy.deepcopy(data["sonny_schedule"]); sc11["pi_P1"] = 664578
    expect_reject("dusart_pi_wrong", lambda: verify_dusart_and_tail_domain(sc11))

    # 12. Direct Shearer failure (K_parent too small -> negative activity)
    expect_reject("shearer_small_K", lambda: compute_shearer_exact(100, data["sonny_schedule"]["P0"]))

    # 13. Direct schedule distortion violation ((b - a)*p <= b)
    sc13 = copy.deepcopy(data["sonny_schedule"]); sc13["deltas_num"][0] = 999999
    expect_reject("invalid_distortion", lambda: build_schedule(sc13, [2,3,5,7,11,13,17,19,23,29,31] + ctx["primes_gt31"]))

    # 14. Direct L_tail_hi below T_3 (lowered by 1 part in 10^9)
    l_tail_mp = Fraction(int(data["sonny_schedule"]["mpfr_dyadic_256"]["L_tail_hi"]), 1 << 256)
    expect_reject("L_tail_below_T3", lambda: fail("T3") if ctx["T3_ub"] > l_tail_mp * Fraction(999999999, 1000000000) else None)

    # 15. Direct E_max coverage violation in tilt (Pass-1 tilt_E_max=60 omits d2*d3 factor)
    p15 = copy.deepcopy(data["parameters"]); p15["tilt_E_max"] = 60
    expect_reject("tilt_E_max_too_small", lambda: compute_exact_tilted_rho(p15, ctx["primes_gt31"][:200], ctx["a_arr"][:200], ctx["b_arr"][:200], Fraction(1), [Fraction(1), Fraction(0), Fraction(0), Fraction(0)]))

    # 16. Direct peeling missing 31-smooth modulus (13090 omitted)
    p16 = copy.deepcopy(data["parameters"]); p16["deleted_31_smooth_moduli"] = []
    expect_reject("peel_missing_13090", lambda: compute_peeling_costs(data["sonny_schedule"], p16, ctx["primes_gt31"], ctx["a_arr"], ctx["b_arr"], ctx["W_vec"], ctx["u3_tail"]))

    # 17. Direct peeling wrong peeled_moduli_count
    p17 = copy.deepcopy(data["parameters"]); p17["peeled_moduli_count"] = 17
    expect_reject("peel_count_wrong", lambda: compute_peeling_costs(data["sonny_schedule"], p17, ctx["primes_gt31"], ctx["a_arr"], ctx["b_arr"], ctx["W_vec"], ctx["u3_tail"]))

    # 18. Direct peeling repeated largest prime (13081 down to 13040 hits repeated prime 37 or 41 or p^2)
    p18 = copy.deepcopy(data["parameters"]); p18["excluded_min_modulus"] = 13000; p18["peeled_moduli_count"] = 99
    expect_reject("peel_repeated_prime", lambda: compute_peeling_costs(data["sonny_schedule"], p18, ctx["primes_gt31"], ctx["a_arr"], ctx["b_arr"], ctx["W_vec"], ctx["u3_tail"]))

    # 19. Direct MPFR contradiction failure if smooth credit is dropped
    expect_reject("drop_smooth_credit", lambda: fail("no_contradiction") if (ctx["final_mpfr_ub"] + ctx["smooth_gain_lo"] >= 1) else None)

    # 20. Direct Arb contradiction failure if tilted cubic averaging is dropped
    l_tail_ar = Fraction(int(data["sonny_schedule"]["arb_dyadic_256"]["L_tail_hi"]), 1 << 256)
    expect_reject("drop_cubic_tilt", lambda: fail("no_contradiction") if (ctx["final_arb_ub"] + l_tail_ar * (1 - ctx["rho_ub"]) >= 1) else None)

    # 21. Strict JSON parser rejects floats
    expect_reject("json_float_reject", lambda: parse_strict_json(b'{"x": 0.157}'))

    # 22. Strict JSON parser rejects duplicate keys
    expect_reject("json_dup_key_reject", lambda: parse_strict_json(b'{"a": 1, "a": 2}'))

    return 24


def main():
    if len(sys.argv) != 2:
        print("REJECTED: usage: verify_c90a_ub_independent.py <cert.json>")
        return 1
    cert_path = Path(sys.argv[1])
    try:
        raw = cert_path.read_bytes()
    except OSError as exc:
        print("REJECTED: cannot read certificate: " + str(exc))
        return 1
    try:
        cert_sha = sha256_hex(raw)
        data = parse_strict_json(raw)
        ctx = verify_certificate_obj(data, full_run=True)
        n_nc = run_negative_controls(data, ctx)
    except VerificationError as exc:
        print("REJECTED: " + str(exc))
        return 1
    except Exception as exc:
        print("REJECTED: unexpected_error: " + type(exc).__name__ + ": " + str(exc))
        return 1

    print("STATUS: VERIFIED")
    print("WORLD_RECORD: WR90")
    print("CONSTANT: C_90a (upper, unconditional=false, MIT+Apache-2.0 bridge)")
    print("CERT_SHA256: " + cert_sha)
    print("SOTA_SHA256: " + ctx["sota_sha"])
    print("BRIDGE_SHA256: " + ctx["bridge_sha"])
    print("SCHEDULE_SHA256: " + ctx["sched_sha"])
    print("CERTIFIED_BOUND: C_90a <= " + str(ctx["target_ub"]) + " (excludes min modulus >= " + str(ctx["excl_min"]) + ")")
    print("LIVE_SOTA_COMPARISON: beats main (" + str(ctx["live_main"]) + ") by " + str(ctx["live_main"] - ctx["target_ub"]) + " and open PR #1143 (" + str(ctx["live_pr"]) + ") by " + str(ctx["live_pr"] - ctx["target_ub"]))
    print("TILT_2D_D2D3_RHO_UB: <= " + fmt_fixed12_ceil(ctx["rho_ub"]) + " (atoms=" + str(ctx["n_atoms"]) + " r0<=" + fmt_fixed12_ceil(ctx["r0_ub"]) + " r23<=" + fmt_fixed12_ceil(ctx["r23_ub"]) + ")")
    print("SMOOTH_CREDIT_LO: >= " + fmt_fixed12_floor(ctx["smooth_gain_lo"]) + " (rows=" + str(ctx["smooth_rows"]) + ")")
    print("PEELING_COST_UB: <= " + fmt_fixed12_ceil(ctx["total_cost_ub"]) + " (peeled=" + str(ctx["n_peeled"]) + "+13090 cost_13081<=" + fmt_fixed12_ceil(ctx["cost_13081_ub"]) + ")")
    print("FINAL_MPFR_UB: <= " + fmt_fixed12_ceil(ctx["final_mpfr_ub"]) + " (margin >= " + fmt_fixed12_floor(ctx["margin_mpfr_lo"]) + ")")
    print("FINAL_ARB_UB: <= " + fmt_fixed12_ceil(ctx["final_arb_ub"]) + " (margin >= " + fmt_fixed12_floor(ctx["margin_arb_lo"]) + ")")
    print("BUILTIN_NEGATIVE_CONTROLS: " + str(n_nc) + "/" + str(n_nc) + " REJECTED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
