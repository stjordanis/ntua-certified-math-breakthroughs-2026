import hashlib
import math
import sys
from fractions import Fraction
from pathlib import Path

EXPECTED_SCHEMA = "wr89_c22b_ub_v1"
EXPECTED_SOTA_SHA256 = "c9f0f3e334a23401086d871b959a15c28fe3f3f8703c39572a36a5a3f9b94ba1"
BITS = 80
ONE = 1 << BITS
MASK = ONE - 1
FOUR_ONE = 4 << BITS
FACT = [math.factorial(i) for i in range(28)]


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
        if ch == '{':
            pos += 1
            obj = {}
            skip_ws()
            if pos < n and s[pos] == '}':
                pos += 1
                return obj
            while True:
                skip_ws()
                if pos >= n or s[pos] != '"':
                    fail("expected object key string")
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
                    fail("expected comma or closing brace")
                pos += 1
        if ch == '[':
            pos += 1
            arr = []
            skip_ws()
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
                    fail("expected comma or closing bracket")
                pos += 1
        if ch == 't' and s[pos:pos + 4] == "true":
            pos += 4
            return True
        if ch == 'f' and s[pos:pos + 5] == "false":
            pos += 5
            return False
        if ch == 'n' and s[pos:pos + 4] == "null":
            pos += 4
            return None
        if ch == '-' or ch in "0123456789":
            return parse_int()
        fail("unexpected token in JSON")

    val = parse_val(0)
    skip_ws()
    if pos != n:
        fail("trailing data after JSON document")
    return val


def canonical_json_str(val):
    if val is None:
        return "null"
    if isinstance(val, bool):
        return "true" if val else "false"
    if isinstance(val, int):
        return str(val)
    if isinstance(val, str):
        out = ['"']
        for ch in val:
            oc = ord(ch)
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
            elif oc < 32 or oc > 126:
                out.append("\\u%04x" % oc)
            else:
                out.append(ch)
        out.append('"')
        return "".join(out)
    if isinstance(val, list):
        return "[" + ",".join(canonical_json_str(x) for x in val) + "]"
    if isinstance(val, dict):
        items = []
        for k in sorted(val.keys()):
            items.append(canonical_json_str(k) + ":" + canonical_json_str(val[k]))
        return "{" + ",".join(items) + "}"
    fail("unsupported type in canonical JSON")


# ---------------- Pure-Integer 80-Bit Interval Arithmetic ----------------

def is_exact_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def require_int(x, label):
    if not is_exact_int(x):
        fail(label + " must be exact integer")
    return x


def require_frac_pair(val, label):
    if not isinstance(val, list) or len(val) != 2:
        fail(label + " must be [num, den]")
    a, b = val[0], val[1]
    if not is_exact_int(a) or not is_exact_int(b) or b <= 0:
        fail(label + " must have integer num and positive integer den")
    return Fraction(a, b)


def iv_from_frac(p, q):
    if q <= 0:
        fail("interval denominator must be positive")
    num = p * ONE
    return (num // q, -((-num) // q))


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
    lo = p1 if p1 < p2 else p2
    if p3 < lo:
        lo = p3
    if p4 < lo:
        lo = p4
    hi = p1 if p1 > p2 else p2
    if p3 > hi:
        hi = p3
    if p4 > hi:
        hi = p4
    return (lo >> BITS, (hi + MASK) >> BITS)


def iv_sq(a):
    a0, a1 = a
    if a0 >= 0:
        return ((a0 * a0) >> BITS, (a1 * a1 + MASK) >> BITS)
    if a1 <= 0:
        return ((a1 * a1) >> BITS, (a0 * a0 + MASK) >> BITS)
    m = -a0 if -a0 > a1 else a1
    return (0, (m * m + MASK) >> BITS)


def iv_scale_int(a, k):
    return (a[0] * k, a[1] * k) if k >= 0 else (a[1] * k, a[0] * k)


def iv_div_int(a, k):
    if k <= 0:
        fail("iv_div_int requires positive divisor")
    return (a[0] // k, -((-a[1]) // k))


def iv_div(a, b):
    b0, b1 = b
    if b0 > 0:
        inv = ((ONE * ONE) // b1, (ONE * ONE + b0 - 1) // b0)
        return iv_mul(a, inv)
    if b1 < 0:
        return iv_neg(iv_div(a, (-b1, -b0)))
    fail("interval division by interval containing zero")


def iv_sqrt(a):
    a0, a1 = a
    if a0 < 0:
        fail("iv_sqrt of negative interval")
    lo = math.isqrt(a0 << BITS)
    s1 = a1 << BITS
    hi = math.isqrt(s1)
    if hi * hi < s1:
        hi += 1
    return (lo, hi)


def iv_abs(a):
    if a[0] >= 0:
        return a
    if a[1] <= 0:
        return (-a[1], -a[0])
    return (0, -a[0] if -a[0] > a[1] else a[1])


def compute_pi_iv():
    SBITS = BITS + 24
    SONE = 1 << SBITS

    def atan_inv(m, terms):
        lo_s = 0
        hi_s = 0
        m2 = m * m
        pw = m
        for k in range(terms):
            d = (2 * k + 1) * pw
            t_lo = SONE // d
            t_hi = (SONE + d - 1) // d
            if k % 2 == 0:
                lo_s += t_lo
                hi_s += t_hi
            else:
                lo_s -= t_hi
                hi_s -= t_lo
            pw *= m2
        d_tail = (2 * terms + 1) * pw
        t_err = (SONE + d_tail - 1) // d_tail
        if terms % 2 == 0:
            hi_s += t_err
        else:
            lo_s -= t_err
        return (lo_s, hi_s)

    a5 = atan_inv(5, 22)
    a239 = atan_inv(239, 10)
    p_lo = 16 * a5[0] - 4 * a239[1]
    p_hi = 16 * a5[1] - 4 * a239[0]
    sh = SBITS - BITS
    return (p_lo >> sh, (p_hi + (1 << sh) - 1) >> sh)


PI_IV = compute_pi_iv()
TWO_PI_IV = (2 * PI_IV[0], 2 * PI_IV[1])
HALF_PI_IV = (PI_IV[0] >> 1, (PI_IV[1] + 1) >> 1)
HP_MID = (HALF_PI_IV[0] + HALF_PI_IV[1]) >> 1


def sincos_pt(x_int):
    if x_int >= 0:
        q = (x_int + (HP_MID >> 1)) // HP_MID
    else:
        q = -((-x_int + (HP_MID >> 1)) // HP_MID)
    if q >= 0:
        r = (x_int - q * HALF_PI_IV[1], x_int - q * HALF_PI_IV[0])
    else:
        r = (x_int - q * HALF_PI_IV[0], x_int - q * HALF_PI_IV[1])
    rm = (r[0] + r[1]) >> 1
    dr = max(rm - r[0], r[1] - rm) + 2
    G = 16
    SG = BITS + G
    SGM = (1 << SG) - 1
    rm_g = rm << G
    c_lo = 1 << SG
    c_hi = 1 << SG
    s_lo = rm_g
    s_hi = rm_g
    p_lo = rm_g
    p_hi = rm_g
    for n in range(2, 24):
        if rm_g >= 0:
            p_lo = (p_lo * rm_g) >> SG
            p_hi = (p_hi * rm_g + SGM) >> SG
        else:
            p_lo_new = (p_hi * rm_g) >> SG
            p_hi_new = (p_lo * rm_g + SGM) >> SG
            p_lo, p_hi = p_lo_new, p_hi_new
        fn = FACT[n]
        t_lo = p_lo // fn
        t_hi = -((-p_hi) // fn)
        if (n & 1) == 0:
            if ((n >> 1) & 1) == 0:
                c_lo += t_lo
                c_hi += t_hi
            else:
                c_lo -= t_hi
                c_hi -= t_lo
        else:
            if ((n >> 1) & 1) == 0:
                s_lo += t_lo
                s_hi += t_hi
            else:
                s_lo -= t_hi
                s_hi -= t_lo
    if rm_g >= 0:
        p24 = (p_hi * rm_g + SGM) >> SG
    else:
        p24 = (p_lo * rm_g) >> SG
    rem = (abs(p24) // FACT[24]) + 4
    c_iv = (max(-ONE, ((c_lo - rem) >> G) - dr), min(ONE, (((c_hi + rem) + (1 << G) - 1) >> G) + dr))
    s_iv = (max(-ONE, ((s_lo - rem) >> G) - dr), min(ONE, (((s_hi + rem) + (1 << G) - 1) >> G) + dr))
    qm = q & 3
    if qm == 0:
        return s_iv, c_iv
    if qm == 1:
        return c_iv, (-s_iv[1], -s_iv[0])
    if qm == 2:
        return (-s_iv[1], -s_iv[0]), (-c_iv[1], -c_iv[0])
    return (-c_iv[1], -c_iv[0]), s_iv


def sincos_iv_from_pt(rad, sm, cm):
    if rad == 0:
        return sm, cm
    h_iv = (-rad, rad)
    h2_hi = (((rad * rad + MASK) >> BITS) >> 1) + 2
    s_lin = iv_add(sm, iv_mul(cm, h_iv))
    c_lin = iv_sub(cm, iv_mul(sm, h_iv))
    return (max(-ONE, s_lin[0] - h2_hi), min(ONE, s_lin[1] + h2_hi)), (max(-ONE, c_lin[0] - h2_hi), min(ONE, c_lin[1] + h2_hi))


def sincos_iv(x):
    x0, x1 = x
    if x0 == x1:
        return sincos_pt(x0)
    xm = (x0 + x1) >> 1
    rad = max(xm - x0, x1 - xm)
    sm, cm = sincos_pt(xm)
    return sincos_iv_from_pt(rad, sm, cm)


def atan_pos_iv(x_iv):
    if x_iv[0] < 0:
        fail("atan_pos_iv requires nonnegative interval")

    def atan_pt(xv):
        if xv == 0:
            return (0, 0)
        v = (xv, xv)
        for _ in range(4):
            sq = iv_sqrt(iv_add((ONE, ONE), iv_sq(v)))
            v = iv_div(v, iv_add((ONE, ONE), sq))
        v2 = iv_sq(v)
        pw = v
        acc = v
        for k in range(1, 18):
            pw = iv_mul(pw, v2)
            term = iv_div_int(pw, 2 * k + 1)
            if (k & 1) == 1:
                acc = iv_sub(acc, term)
            else:
                acc = iv_add(acc, term)
        pw_rem = iv_mul(pw, v2)
        err = (pw_rem[1] // 37) + 4
        return (16 * (acc[0] - err), 16 * (acc[1] + err))

    r0 = atan_pt(x_iv[0])
    r1 = atan_pt(x_iv[1])
    return (r0[0], r1[1])


def fmt_dec_up(fr, digits):
    scale = 10 ** digits
    num = fr.numerator * scale
    den = fr.denominator
    val = (num + den - 1) // den if num >= 0 else -((-num) // den)
    neg = val < 0
    if neg:
        val = -val
    ip = val // scale
    fp = val % scale
    return ("-" if neg else "") + str(ip) + "." + str(fp).zfill(digits)


def fmt_dec_dn(fr, digits):
    scale = 10 ** digits
    num = fr.numerator * scale
    den = fr.denominator
    val = num // den
    neg = val < 0
    if neg:
        val = -val
    ip = val // scale
    fp = val % scale
    return ("-" if neg else "") + str(ip) + "." + str(fp).zfill(digits)


# ---------------- Superhelix Model & 4-Pillar Verifier ----------------

class SuperhelixCert:
    def __init__(self, cert):
        self.N = require_int(cert.get("N"), "N")
        self.K_ORD = require_int(cert.get("K_ORD"), "K_ORD")
        self.DEN = require_int(cert.get("DEN"), "DEN")
        if not (1 <= self.N <= 10 ** 6 and 1 <= self.K_ORD <= 64 and self.DEN > 0):
            fail("N, K_ORD, DEN outside safe domain")
        lam_fr = require_frac_pair(cert.get("lam_exact"), "lam_exact")
        if lam_fr <= 0:
            fail("lam_exact must be positive")
        self.lam_fr = lam_fr
        self.lam_iv = iv_from_frac(lam_fr.numerator, lam_fr.denominator)
        self.R_n = require_int(cert.get("R_n"), "R_n")
        self.h_n = require_int(cert.get("h_n"), "h_n")
        if self.R_n <= 0 or self.h_n <= 0:
            fail("R_n and h_n must be positive")
        self.R_iv = iv_from_frac(self.R_n, self.DEN)
        self.h_iv = iv_from_frac(self.h_n, self.DEN)
        s_iv = iv_sqrt(iv_add(iv_sq(self.R_iv), iv_sq(self.h_iv)))
        self.hs_iv = iv_div(self.h_iv, s_iv)
        self.Rs_iv = iv_div(self.R_iv, s_iv)

        def load_arr(key, exp_len):
            arr = cert.get(key)
            if not isinstance(arr, list) or len(arr) != exp_len:
                fail(key + " length mismatch")
            return [iv_from_frac(require_int(v, key), self.DEN) for v in arr]

        K = self.K_ORD
        pa_iv = load_arr("pa_n", K + 1)
        qa_iv = load_arr("qa_n", K)
        wa_iv = load_arr("wa_n", K)
        pi_iv = load_arr("pi_n", K + 1)
        qi_iv = load_arr("qi_n", K)
        wi_iv = load_arr("wi_n", K)
        self.pa_iv, self.qa_iv, self.wa_iv = pa_iv, qa_iv, wa_iv
        self.pi_iv, self.qi_iv, self.wi_iv = pi_iv, qi_iv, wi_iv

        pa_pi = [pa_iv[k] if (k & 1) == 0 else iv_neg(pa_iv[k]) for k in range(K + 1)]
        qa_pi = [qa_iv[k - 1] if (k & 1) == 0 else iv_neg(qa_iv[k - 1]) for k in range(1, K + 1)]
        wa_pi = [wa_iv[k - 1] if (k & 1) == 0 else iv_neg(wa_iv[k - 1]) for k in range(1, K + 1)]
        pi_pi = [pi_iv[k] if (k & 1) == 0 else iv_neg(pi_iv[k]) for k in range(K + 1)]
        qi_pi = [qi_iv[k - 1] if (k & 1) == 0 else iv_neg(qi_iv[k - 1]) for k in range(1, K + 1)]
        wi_pi = [wi_iv[k - 1] if (k & 1) == 0 else iv_neg(wi_iv[k - 1]) for k in range(1, K + 1)]
        self.STRANDS = [
            (-1, pa_pi, qa_pi, wa_pi),
            (-1, pi_pi, qi_pi, wi_pi),
            (+1, pa_iv, qa_iv, wa_iv),
            (+1, pi_iv, qi_iv, wi_iv),
        ]
    def eval_kin_derivs(self, u_iv, p_c, q_c, w_c):
        N = self.N
        K = self.K_ORD
        u0, u1 = u_iv
        um = (u0 + u1) >> 1
        rad = max(um - u0, u1 - um)
        s1m, c1m = sincos_pt(um)
        skm, ckm = s1m, c1m
        p = p_c[0]
        p1 = p2 = p3 = (0, 0)
        q = q1 = q2 = q3 = (0, 0)
        w = w1 = w2 = w3 = (0, 0)
        for k in range(1, K + 1):
            if k > 1:
                skn = iv_add(iv_mul(skm, c1m), iv_mul(ckm, s1m))
                ckn = iv_sub(iv_mul(ckm, c1m), iv_mul(skm, s1m))
                skm = (max(-ONE, skn[0]), min(ONE, skn[1]))
                ckm = (max(-ONE, ckn[0]), min(ONE, ckn[1]))
            if rad == 0:
                sk, ck = skm, ckm
            else:
                sk, ck = sincos_iv_from_pt(k * rad, skm, ckm)
            k2 = k * k
            k3 = k2 * k
            pc, qc, wc = p_c[k], q_c[k - 1], w_c[k - 1]
            pck = iv_mul(pc, ck)
            psk = iv_mul(pc, sk)
            qsk = iv_mul(qc, sk)
            qck = iv_mul(qc, ck)
            wsk = iv_mul(wc, sk)
            wck = iv_mul(wc, ck)
            p = iv_add(p, pck)
            p1 = iv_sub(p1, iv_scale_int(psk, k))
            p2 = iv_sub(p2, iv_scale_int(pck, k2))
            p3 = iv_add(p3, iv_scale_int(psk, k3))
            q = iv_add(q, qsk)
            q1 = iv_add(q1, iv_scale_int(qck, k))
            q2 = iv_sub(q2, iv_scale_int(qsk, k2))
            q3 = iv_sub(q3, iv_scale_int(qck, k3))
            w = iv_add(w, wsk)
            w1 = iv_add(w1, iv_scale_int(wck, k))
            w2 = iv_sub(w2, iv_scale_int(wsk, k2))
            w3 = iv_sub(w3, iv_scale_int(wck, k3))
        A = iv_sub(self.R_iv, p)
        A1 = iv_neg(p1)
        A2 = iv_neg(p2)
        A3 = iv_neg(p3)
        B = iv_sub(iv_mul(self.Rs_iv, w), iv_mul(self.hs_iv, q))
        B1 = iv_sub(iv_mul(self.Rs_iv, w1), iv_mul(self.hs_iv, q1))
        B2 = iv_sub(iv_mul(self.Rs_iv, w2), iv_mul(self.hs_iv, q2))
        B3 = iv_sub(iv_mul(self.Rs_iv, w3), iv_mul(self.hs_iv, q3))
        N2 = N * N
        N3 = N2 * N
        Dr1 = iv_sub(A1, iv_div_int(B, N))
        Dt1 = iv_add(B1, iv_div_int(A, N))
        Dz1 = iv_add(iv_div_int(self.h_iv, N), iv_add(iv_mul(self.Rs_iv, q1), iv_mul(self.hs_iv, w1)))
        Dr2 = iv_sub(iv_sub(A2, iv_div_int(iv_scale_int(B1, 2), N)), iv_div_int(A, N2))
        Dt2 = iv_sub(iv_add(B2, iv_div_int(iv_scale_int(A1, 2), N)), iv_div_int(B, N2))
        Dz2 = iv_add(iv_mul(self.Rs_iv, q2), iv_mul(self.hs_iv, w2))
        Dr3 = iv_add(iv_sub(iv_sub(A3, iv_div_int(iv_scale_int(B2, 3), N)), iv_div_int(iv_scale_int(A1, 3), N2)), iv_div_int(B, N3))
        Dt3 = iv_sub(iv_sub(iv_add(B3, iv_div_int(iv_scale_int(A2, 3), N)), iv_div_int(iv_scale_int(B1, 3), N2)), iv_div_int(A, N3))
        Dz3 = iv_add(iv_mul(self.Rs_iv, q3), iv_mul(self.hs_iv, w3))

        sp2 = iv_add(iv_add(iv_sq(Dr1), iv_sq(Dt1)), iv_sq(Dz1))
        if sp2[0] <= 0:
            fail("speed squared not strictly positive")
        sp_sq = iv_sqrt(sp2)
        sp = iv_mul(self.lam_iv, sp_sq)
        acc2 = iv_add(iv_add(iv_sq(Dr2), iv_sq(Dt2)), iv_sq(Dz2))
        dot12 = iv_add(iv_add(iv_mul(Dr1, Dr2), iv_mul(Dt1, Dt2)), iv_mul(Dz1, Dz2))
        dot13 = iv_add(iv_add(iv_mul(Dr1, Dr3), iv_mul(Dt1, Dt3)), iv_mul(Dz1, Dz3))
        dot23 = iv_add(iv_add(iv_mul(Dr2, Dr3), iv_mul(Dt2, Dt3)), iv_mul(Dz2, Dz3))

        sp2_p = iv_scale_int(dot12, 2)
        sp2_pp = iv_scale_int(iv_add(acc2, dot13), 2)
        sp_d2 = iv_div(
            iv_mul(self.lam_iv, iv_sub(iv_scale_int(iv_mul(sp2, sp2_pp), 2), iv_sq(sp2_p))),
            iv_scale_int(iv_mul(sp2, sp_sq), 4),
        )
        lam2 = iv_sq(self.lam_iv)
        F = iv_sub(iv_mul(lam2, iv_mul(sp2, iv_sq(sp2))), iv_sub(iv_mul(sp2, acc2), iv_sq(dot12)))
        Fp = iv_sub(
            iv_scale_int(iv_mul(lam2, iv_mul(iv_sq(sp2), dot12)), 6),
            iv_scale_int(iv_sub(iv_mul(sp2, dot23), iv_mul(dot12, dot13)), 2),
        )
        zdev = iv_add(iv_mul(self.Rs_iv, q), iv_mul(self.hs_iv, w))
        return sp, F, Fp, Dz1, Dz2, sp_d2, zdev

    def eval_ABZ(self, u_iv, p_c, q_c, w_c, need_deriv):
        K = self.K_ORD
        u0, u1 = u_iv
        um = (u0 + u1) >> 1
        rad = max(um - u0, u1 - um)
        s1m, c1m = sincos_pt(um)
        skm, ckm = s1m, c1m
        p = p_c[0]
        q = w = p1 = q1 = w1 = (0, 0)
        for k in range(1, K + 1):
            if k > 1:
                skn = iv_add(iv_mul(skm, c1m), iv_mul(ckm, s1m))
                ckn = iv_sub(iv_mul(ckm, c1m), iv_mul(skm, s1m))
                skm = (max(-ONE, skn[0]), min(ONE, skn[1]))
                ckm = (max(-ONE, ckn[0]), min(ONE, ckn[1]))
            if rad == 0:
                sk, ck = skm, ckm
            else:
                sk, ck = sincos_iv_from_pt(k * rad, skm, ckm)
            pc, qc, wc = p_c[k], q_c[k - 1], w_c[k - 1]
            p = iv_add(p, iv_mul(pc, ck))
            q = iv_add(q, iv_mul(qc, sk))
            w = iv_add(w, iv_mul(wc, sk))
            if need_deriv:
                p1 = iv_sub(p1, iv_scale_int(iv_mul(pc, sk), k))
                q1 = iv_add(q1, iv_scale_int(iv_mul(qc, ck), k))
                w1 = iv_add(w1, iv_scale_int(iv_mul(wc, ck), k))
        A = iv_sub(self.R_iv, p)
        B = iv_sub(iv_mul(self.Rs_iv, w), iv_mul(self.hs_iv, q))
        Z = iv_add(iv_mul(self.Rs_iv, q), iv_mul(self.hs_iv, w))
        if not need_deriv:
            return A, B, Z
        A1 = iv_neg(p1)
        B1 = iv_sub(iv_mul(self.Rs_iv, w1), iv_mul(self.hs_iv, q1))
        Z1 = iv_add(iv_mul(self.Rs_iv, q1), iv_mul(self.hs_iv, w1))
        return A, B, Z, A1, B1, Z1

    def eval_d2_and_grad(self, s1, s2, u_iv, d_iv, need_grad):
        N = self.N
        c1, p1c, q1c, w1c = self.STRANDS[s1]
        c2, p2c, q2c, w2c = self.STRANDS[s2]
        u2_iv = iv_add(u_iv, d_iv)
        sd, cd = sincos_iv(iv_div_int(d_iv, N))
        lam2 = iv_sq(self.lam_iv)
        if not need_grad:
            A1, B1, Z1 = self.eval_ABZ(u_iv, p1c, q1c, w1c, False)
            A2, B2, Z2 = self.eval_ABZ(u2_iv, p2c, q2c, w2c, False)
            X2 = iv_sub(iv_mul(A2, cd), iv_mul(B2, sd))
            Y2 = iv_add(iv_mul(A2, sd), iv_mul(B2, cd))
            if c1 < 0:
                A1, B1 = iv_neg(A1), iv_neg(B1)
            if c2 < 0:
                X2, Y2 = iv_neg(X2), iv_neg(Y2)
            dx = iv_sub(A1, X2)
            dy = iv_sub(B1, Y2)
            dz = iv_sub(Z1, iv_add(iv_div_int(iv_mul(self.h_iv, d_iv), N), Z2))
            return iv_mul(lam2, iv_add(iv_add(iv_sq(dx), iv_sq(dy)), iv_sq(dz)))
        A1, B1, Z1, A1p, B1p, Z1p = self.eval_ABZ(u_iv, p1c, q1c, w1c, True)
        A2, B2, Z2, A2p, B2p, Z2p = self.eval_ABZ(u2_iv, p2c, q2c, w2c, True)
        X2 = iv_sub(iv_mul(A2, cd), iv_mul(B2, sd))
        Y2 = iv_add(iv_mul(A2, sd), iv_mul(B2, cd))
        X2_du = iv_sub(iv_mul(A2p, cd), iv_mul(B2p, sd))
        Y2_du = iv_add(iv_mul(A2p, sd), iv_mul(B2p, cd))
        X2_dd = iv_sub(X2_du, iv_div_int(Y2, N))
        Y2_dd = iv_add(Y2_du, iv_div_int(X2, N))
        if c1 < 0:
            A1, B1, A1p, B1p = iv_neg(A1), iv_neg(B1), iv_neg(A1p), iv_neg(B1p)
        if c2 < 0:
            X2, Y2, X2_du, Y2_du, X2_dd, Y2_dd = iv_neg(X2), iv_neg(Y2), iv_neg(X2_du), iv_neg(Y2_du), iv_neg(X2_dd), iv_neg(Y2_dd)
        dx = iv_sub(A1, X2)
        dy = iv_sub(B1, Y2)
        dz = iv_sub(Z1, iv_add(iv_div_int(iv_mul(self.h_iv, d_iv), N), Z2))
        d2 = iv_mul(lam2, iv_add(iv_add(iv_sq(dx), iv_sq(dy)), iv_sq(dz)))
        ddx_du = iv_sub(A1p, X2_du)
        ddy_du = iv_sub(B1p, Y2_du)
        ddz_du = iv_sub(Z1p, Z2p)
        ddx_dd = iv_neg(X2_dd)
        ddy_dd = iv_neg(Y2_dd)
        ddz_dd = iv_neg(iv_add(iv_div_int(self.h_iv, N), Z2p))
        gd_u = iv_scale_int(iv_mul(lam2, iv_add(iv_add(iv_mul(dx, ddx_du), iv_mul(dy, ddy_du)), iv_mul(dz, ddz_du))), 2)
        gd_d = iv_scale_int(iv_mul(lam2, iv_add(iv_add(iv_mul(dx, ddx_dd), iv_mul(dy, ddy_dd)), iv_mul(dz, ddz_dd))), 2)
        return d2, gd_u, gd_d

    def eval_strand_xyz(self, sidx, u_iv, need_deriv, scaled=True):
        N = self.N
        c_s, p_c, q_c, w_c = self.STRANDS[sidx]
        if not need_deriv:
            A, B, Z0 = self.eval_ABZ(u_iv, p_c, q_c, w_c, False)
            t_iv = iv_div_int(u_iv, N)
            st, ct = sincos_iv(t_iv)
            X = iv_sub(iv_mul(A, ct), iv_mul(B, st))
            Y = iv_add(iv_mul(A, st), iv_mul(B, ct))
            if c_s < 0:
                X, Y = iv_neg(X), iv_neg(Y)
            Z = iv_add(iv_mul(self.h_iv, t_iv), Z0)
            if scaled:
                return iv_mul(self.lam_iv, X), iv_mul(self.lam_iv, Y), iv_mul(self.lam_iv, Z)
            return X, Y, Z
        A, B, Z0, A1, B1, Z1 = self.eval_ABZ(u_iv, p_c, q_c, w_c, True)
        t_iv = iv_div_int(u_iv, N)
        st, ct = sincos_iv(t_iv)
        X = iv_sub(iv_mul(A, ct), iv_mul(B, st))
        Y = iv_add(iv_mul(A, st), iv_mul(B, ct))
        Dr = iv_sub(A1, iv_div_int(B, N))
        Dt = iv_add(B1, iv_div_int(A, N))
        dX = iv_sub(iv_mul(Dr, ct), iv_mul(Dt, st))
        dY = iv_add(iv_mul(Dr, st), iv_mul(Dt, ct))
        if c_s < 0:
            X, Y = iv_neg(X), iv_neg(Y)
            dX, dY = iv_neg(dX), iv_neg(dY)
        Z = iv_add(iv_mul(self.h_iv, t_iv), Z0)
        dZ = iv_add(iv_div_int(self.h_iv, N), Z1)
        if scaled:
            return (
                iv_mul(self.lam_iv, X),
                iv_mul(self.lam_iv, Y),
                iv_mul(self.lam_iv, Z),
                iv_mul(self.lam_iv, dX),
                iv_mul(self.lam_iv, dY),
                iv_mul(self.lam_iv, dZ),
            )
        return X, Y, Z, dX, dY, dZ

    def eval_FGZ(self, sidx, u_iv, p_a, p_b, need_deriv):
        if not need_deriv:
            X, Y, Z = self.eval_strand_xyz(sidx, u_iv, False, scaled=False)
            F = iv_add(iv_scale_int(X, p_a), iv_scale_int(Y, p_b))
            G = iv_sub(iv_scale_int(X, p_b), iv_scale_int(Y, p_a))
            return F, G, Z
        X, Y, Z, dX, dY, dZ = self.eval_strand_xyz(sidx, u_iv, True, scaled=False)
        F = iv_add(iv_scale_int(X, p_a), iv_scale_int(Y, p_b))
        G = iv_sub(iv_scale_int(X, p_b), iv_scale_int(Y, p_a))
        dF = iv_add(iv_scale_int(dX, p_a), iv_scale_int(dY, p_b))
        return F, G, Z, dF, dZ


def validate_numeric_domains(cert):
    N = require_int(cert.get("N"), "N")
    K_ORD = require_int(cert.get("K_ORD"), "K_ORD")
    if not (1 <= N <= 10 ** 6):
        fail("N must be in [1, 10^6]")
    if not (1 <= K_ORD <= 64):
        fail("K_ORD must be in [1, 64]")
    delta_tail = require_int(cert.get("body_delta_tail_int"), "body_delta_tail_int")
    cap_u_hi = require_int(cert.get("cap_u_hi_int"), "cap_u_hi_int")
    if not (4 <= delta_tail <= cap_u_hi <= 10000):
        fail("4 <= body_delta_tail_int <= cap_u_hi_int <= 10000 required")
    proj = cert.get("braid_proj")
    if not isinstance(proj, list) or len(proj) != 2:
        fail("braid_proj must be [a, b]")
    p_a = require_int(proj[0], "braid_proj[0]")
    p_b = require_int(proj[1], "braid_proj[1]")
    if not (1 <= abs(p_a) + abs(p_b) <= 10 ** 6):
        fail("1 <= abs(braid_proj[0]) + abs(braid_proj[1]) <= 10^6 required")
    if p_a * p_a + p_b * p_b == 0:
        fail("braid_proj must be nonzero")


EXPECTED_TOP_KEYS = {
    "DEN", "K_ORD", "N", "R_n", "U_HINT_DEN", "Z_DEN",
    "body_delta_tail_int", "body_inner_self_dlo_exact", "body_outer_self_dlo_exact",
    "braid_proj", "cap_r1_exact", "cap_u_hi_int", "cap_z_bot_exact",
    "claimed_bound_exact", "constant_id", "crossing_brackets", "direction",
    "expected_block_twists", "expected_word", "h_n", "interval_bits",
    "kin_cells", "lam_exact", "pa_n", "pi_n", "qa_n", "qi_n",
    "schema_version", "sota_reference", "sota_reference_sha256",
    "tier_classification", "unconditional", "wa_n", "wi_n", "wr_id",
}


def verify_cert_object(cert):
    if not isinstance(cert, dict):
        fail("certificate root must be JSON object")
    if set(cert.keys()) != EXPECTED_TOP_KEYS:
        fail("unexpected or missing top-level certificate keys")
    if cert.get("schema_version") != EXPECTED_SCHEMA:
        fail("schema_version mismatch")
    if cert.get("wr_id") != 89 or cert.get("constant_id") != "C_22b" or cert.get("direction") != "UB":
        fail("wrong WR metadata")
    if cert.get("unconditional") is not True:
        fail("unconditional flag must be true")
    if cert.get("interval_bits") != BITS:
        fail("interval_bits must be 80")

    sota_ref = cert.get("sota_reference")
    if not isinstance(sota_ref, dict):
        fail("missing sota_reference")
    sota_sha = sha256_hex(canonical_json_str(sota_ref).encode("utf-8"))
    if sota_sha != EXPECTED_SOTA_SHA256 or cert.get("sota_reference_sha256") != EXPECTED_SOTA_SHA256:
        fail("sota_reference SHA-256 mismatch")
    sota_val = require_frac_pair(sota_ref.get("sota_value_exact"), "sota_value_exact")
    claimed_ub = require_frac_pair(cert.get("claimed_bound_exact"), "claimed_bound_exact")
    if not (claimed_ub < sota_val):
        fail("claimed_bound_exact does not strictly beat sota_value_exact")

    validate_numeric_domains(cert)
    sh = SuperhelixCert(cert)
    kin_cells = require_int(cert.get("kin_cells"), "kin_cells")
    if kin_cells < 64 or kin_cells > 4096:
        fail("kin_cells out of range")
    delta_tail = require_int(cert.get("body_delta_tail_int"), "body_delta_tail_int")
    if delta_tail > 10000:
        fail("body_delta_tail_int exceeds 10000")
    outer_dlo = require_frac_pair(cert.get("body_outer_self_dlo_exact"), "body_outer_self_dlo_exact")
    inner_dlo = require_frac_pair(cert.get("body_inner_self_dlo_exact"), "body_inner_self_dlo_exact")
    if outer_dlo <= 0 or inner_dlo <= 0:
        fail("self dlo must be positive")
    exp_twists = require_int(cert.get("expected_block_twists"), "expected_block_twists")
    if exp_twists != 4 * sh.N:
        fail("expected_block_twists must equal 4*N")
    r1_fr = require_frac_pair(cert.get("cap_r1_exact"), "cap_r1_exact")
    if r1_fr <= Fraction(1, 1):
        fail("cap_r1_exact must be > 1 for curvature < 1")
    zbot_fr = require_frac_pair(cert.get("cap_z_bot_exact"), "cap_z_bot_exact")
    if zbot_fr >= Fraction(-2, 1):
        fail("cap_z_bot_exact must be < -2")
    cap_u_hi = require_int(cert.get("cap_u_hi_int"), "cap_u_hi_int")
    if not (delta_tail <= cap_u_hi <= 10000):
        fail("cap_u_hi_int must be >= body_delta_tail_int and <= 10000")
    proj = cert.get("braid_proj")
    if not isinstance(proj, list) or len(proj) != 2:
        fail("braid_proj must be [a, b]")
    p_a = require_int(proj[0], "braid_proj[0]")
    p_b = require_int(proj[1], "braid_proj[1]")
    if p_a * p_a + p_b * p_b == 0:
        fail("braid_proj must be nonzero")
    Z_DEN = require_int(cert.get("Z_DEN"), "Z_DEN")
    U_HINT_DEN = require_int(cert.get("U_HINT_DEN"), "U_HINT_DEN")
    if Z_DEN <= 0 or U_HINT_DEN <= 0:
        fail("Z_DEN and U_HINT_DEN must be positive")
    brackets = cert.get("crossing_brackets")
    if not isinstance(brackets, list) or not brackets:
        fail("crossing_brackets must be non-empty list")

    # ---------------- PILLAR 1: 2nd-Order Taylor Kinematics ----------------
    Ia_hi = 0
    Ii_hi = 0
    min_Fa = 1 << 200
    min_Fi = 1 << 200
    min_dza = 1 << 200
    min_dzi = 1 << 200
    Va_hi = 0
    Vi_hi = 0
    zdev_hi = 0
    for i in range(kin_cells):
        ua = (TWO_PI_IV[1] * i) // kin_cells
        ub = (TWO_PI_IV[1] * (i + 1)) // kin_cells if i + 1 < kin_cells else TWO_PI_IV[1]
        um = (ua + ub) >> 1
        h_hi = (ub - ua + 1) >> 1
        u_iv = (ua, ub)
        um_iv = (um, um)

        spa_m, Fa_m, _, dza_m, _, _, _ = sh.eval_kin_derivs(um_iv, sh.pa_iv, sh.qa_iv, sh.wa_iv)
        deriv_iv = (um - h_hi, um + h_hi)
        spa_b, _, Fpa_b, _, dza2_b, spa_d2, zda_b = sh.eval_kin_derivs(deriv_iv, sh.pa_iv, sh.qa_iv, sh.wa_iv)
        spi_m, Fi_m, _, dzi_m, _, _, _ = sh.eval_kin_derivs(um_iv, sh.pi_iv, sh.qi_iv, sh.wi_iv)
        spi_b, _, Fpi_b, _, dzi2_b, spi_d2, zdi_b = sh.eval_kin_derivs(deriv_iv, sh.pi_iv, sh.qi_iv, sh.wi_iv)

        rad_iv = (-h_hi, h_hi)
        Fa_lo = iv_add(Fa_m, iv_mul(Fpa_b, rad_iv))[0]
        Fi_lo = iv_add(Fi_m, iv_mul(Fpi_b, rad_iv))[0]
        dza_lo = iv_add(dza_m, iv_mul(dza2_b, rad_iv))[0]
        dzi_lo = iv_add(dzi_m, iv_mul(dzi2_b, rad_iv))[0]
        if Fa_lo < min_Fa:
            min_Fa = Fa_lo
        if Fi_lo < min_Fi:
            min_Fi = Fi_lo
        if dza_lo < min_dza:
            min_dza = dza_lo
        if dzi_lo < min_dzi:
            min_dzi = dzi_lo
        if spa_b[1] > Va_hi:
            Va_hi = spa_b[1]
        if spi_b[1] > Vi_hi:
            Vi_hi = spi_b[1]
        zdev_hi = max(zdev_hi, abs(zda_b[0]), abs(zda_b[1]), abs(zdi_b[0]), abs(zdi_b[1]))

        h3 = iv_mul(iv_sq((h_hi, h_hi)), (h_hi, h_hi))
        rem_a = iv_div_int(iv_mul(h3, (max(0, spa_d2[0]), max(0, spa_d2[1]))), 3)
        rem_i = iv_div_int(iv_mul(h3, (max(0, spi_d2[0]), max(0, spi_d2[1]))), 3)
        Ia_hi += iv_add(iv_mul((2 * h_hi, 2 * h_hi), spa_m), rem_a)[1]
        Ii_hi += iv_add(iv_mul((2 * h_hi, 2 * h_hi), spi_m), rem_i)[1]

    if min_Fa <= 0 or min_Fi <= 0:
        fail("curvature bound kappa < 1 failed")
    if min_dza <= 0 or min_dzi <= 0:
        fail("vertical monotonicity Z'(u) > 0 failed")

    # 1 block has 4 strands x N periods: L_block = 2*N*(I_a + I_i); twists = 4*N => L_block / (4*N) = (I_a + I_i) / 2!
    bo_ub_fr = Fraction(Ia_hi + Ii_hi, 2 * ONE)
    if not (bo_ub_fr <= claimed_ub):
        fail("certified ropelength per crossing exceeds claimed_bound_exact")
    if not (bo_ub_fr < sota_val):
        fail("certified ropelength per crossing does not beat sota_value_exact")

    # Short-arc self-collision cutoffs: outer_dlo * Va_hi < pi and inner_dlo * Vi_hi < pi
    outer_arc_hi = iv_mul(iv_from_frac(outer_dlo.numerator, outer_dlo.denominator), (Va_hi, Va_hi))[1]
    inner_arc_hi = iv_mul(iv_from_frac(inner_dlo.numerator, inner_dlo.denominator), (Vi_hi, Vi_hi))[1]
    if outer_arc_hi >= PI_IV[0] or inner_arc_hi >= PI_IV[0]:
        fail("short-arc self-collision bound < pi failed")

    # Vertical tail for |delta| >= delta_tail: lam * (delta_tail * h / N - 2 * zdev_hi) > 2
    ztail_iv = iv_mul(sh.lam_iv, iv_sub(iv_div_int(iv_scale_int(sh.h_iv, delta_tail), sh.N), (2 * zdev_hi, 2 * zdev_hi)))
    if ztail_iv[0] <= 2 * ONE:
        fail("vertical tail separation > 2 failed")

    # ---------------- PILLAR 2: 6 Body-vs-Body Distance Quadtrees ----------------
    def certify_body_rect(s1, s2, u_box, d_box):
        stack = [(u_box[0], u_box[1], d_box[0], d_box[1], 0)]
        leaves = 0
        min_lo = 1 << 200
        while stack:
            u0, u1, d0, d1, dep = stack.pop()
            d2_nat = sh.eval_d2_and_grad(s1, s2, (u0, u1), (d0, d1), False)
            if d2_nat[0] > FOUR_ONE:
                leaves += 1
                if d2_nat[0] < min_lo:
                    min_lo = d2_nat[0]
                continue
            um = (u0 + u1) >> 1
            dm = (d0 + d1) >> 1
            hu = (u1 - u0 + 1) >> 1
            hd = (d1 - d0 + 1) >> 1
            d2_m = sh.eval_d2_and_grad(s1, s2, (um, um), (dm, dm), False)
            if d2_m[0] <= FOUR_ONE:
                fail("body collision found at midpoint")
            _, gu, gd = sh.eval_d2_and_grad(s1, s2, (u0, u1), (d0, d1), True)
            err_u = iv_mul(gu, (-hu, hu))
            err_d = iv_mul(gd, (-hd, hd))
            lo_c = d2_m[0] + err_u[0] + err_d[0]
            if lo_c > FOUR_ONE:
                leaves += 1
                if lo_c < min_lo:
                    min_lo = lo_c
                continue
            if leaves + len(stack) > 50000 or dep >= 28:
                fail("body quadtree leaf/depth cap exceeded")
            wu = err_u[1] - err_u[0]
            wd = err_d[1] - err_d[0]
            if wu >= wd:
                stack.append((um, u1, d0, d1, dep + 1))
                stack.append((u0, um, d0, d1, dep + 1))
            else:
                stack.append((u0, u1, dm, d1, dep + 1))
                stack.append((u0, u1, d0, dm, dep + 1))
        return leaves, min_lo

    u_full = (0, TWO_PI_IV[1])
    body_specs = [
        (2, 2, iv_from_frac(outer_dlo.numerator, outer_dlo.denominator)[0], delta_tail * ONE),
        (3, 3, iv_from_frac(inner_dlo.numerator, inner_dlo.denominator)[0], delta_tail * ONE),
        (2, 3, -delta_tail * ONE, delta_tail * ONE),
        (2, 0, -delta_tail * ONE, delta_tail * ONE),
        (2, 1, -delta_tail * ONE, delta_tail * ONE),
        (3, 1, -delta_tail * ONE, delta_tail * ONE),
    ]
    body_leaves = 0
    body_min_d2 = 1 << 200
    for s1, s2, d0_v, d1_v in body_specs:
        lv, ml = certify_body_rect(s1, s2, u_full, (d0_v, d1_v))
        body_leaves += lv
        if ml < body_min_d2:
            body_min_d2 = ml

    # ---------------- PILLAR 3: Exact C1 Cap Interface & Clearances ----------------
    r1_fr = require_frac_pair(cert.get("cap_r1_exact"), "cap_r1_exact")
    if r1_fr <= Fraction(1, 1):
        fail("cap_r1_exact must be > 1 for curvature < 1")
    zbot_fr = require_frac_pair(cert.get("cap_z_bot_exact"), "cap_z_bot_exact")
    if zbot_fr >= Fraction(-2, 1):
        fail("cap_z_bot_exact must be < -2")
    cap_u_hi = require_int(cert.get("cap_u_hi_int"), "cap_u_hi_int")
    if cap_u_hi < delta_tail:
        fail("cap_u_hi_int must be >= body_delta_tail_int")
    r1_iv = iv_from_frac(r1_fr.numerator, r1_fr.denominator)
    zbot_iv = iv_from_frac(zbot_fr.numerator, zbot_fr.denominator)

    # Verify Z(cap_u_hi) > 2 so body u >= cap_u_hi is automatically > 2 above Z <= 0!
    for j in range(4):
        _, _, Z_hi_j = sh.eval_strand_xyz(j, (cap_u_hi * ONE, cap_u_hi * ONE), False, scaled=True)
        if Z_hi_j[0] <= 2 * ONE:
            fail("body height at cap_u_hi_int not > 2")

    xs_iv = []
    sgns = []
    cys_iv = []
    czs_iv = []
    alphas_iv = []
    y1s_iv = []
    z1s_iv = []
    for j in range(4):
        X0, Y0, Z0, dX0, dY0, dZ0 = sh.eval_strand_xyz(j, (0, 0), True, scaled=True)
        # Verify exact join conditions Y0=0, Z0=0, dX0=0 (enclosing 0) and dZ0 > 0!
        if Y0[0] > 0 or Y0[1] < 0 or Z0[0] > 0 or Z0[1] < 0 or dX0[0] > 0 or dX0[1] < 0:
            fail("strand u=0 join symmetry violated")
        if dZ0[0] <= 0:
            fail("strand u=0 dZ not strictly positive")
        spd = iv_sqrt(iv_add(iv_sq(dY0), iv_sq(dZ0)))
        ty = iv_div(dY0, spd)
        tz = iv_div(dZ0, spd)
        if ty[0] > 0:
            sgn = 1
            aty = ty
        elif ty[1] < 0:
            sgn = -1
            aty = iv_neg(ty)
        else:
            fail("ambiguous ty sign at u=0")
        cy = iv_mul(r1_iv, tz) if sgn > 0 else iv_neg(iv_mul(r1_iv, tz))
        cz = iv_neg(iv_mul(r1_iv, aty))
        if tz[1] < aty[0]:
            alpha = iv_sub(HALF_PI_IV, atan_pos_iv(iv_div(tz, aty)))
        else:
            alpha = atan_pos_iv(iv_div(aty, tz))
        y1 = iv_sub(cy, r1_iv) if sgn > 0 else iv_add(cy, r1_iv)
        z1 = cz
        if z1[0] <= zbot_iv[1]:
            fail("Arc1 end z1 not above cap_z_bot")
        xs_iv.append(X0)
        sgns.append(sgn)
        cys_iv.append(cy)
        czs_iv.append(cz)
        alphas_iv.append(alpha)
        y1s_iv.append(y1)
        z1s_iv.append(z1)

    min_xgap = 1 << 200
    for j in range(3):
        gap = iv_sub(xs_iv[j + 1], xs_iv[j])
        if gap[0] <= 2 * ONE:
            fail("adjacent cap endpoint X gap <= 2")
        if gap[0] < min_xgap:
            min_xgap = gap[0]
    R_out = iv_div_int(iv_sub(xs_iv[3], xs_iv[0]), 2)
    R_in = iv_div_int(iv_sub(xs_iv[2], xs_iv[1]), 2)
    c_out = iv_div_int(iv_add(xs_iv[0], xs_iv[3]), 2)
    c_in = iv_div_int(iv_add(xs_iv[1], xs_iv[2]), 2)
    semi_clear = iv_sub(iv_sub(R_out, R_in), iv_abs(iv_sub(c_out, c_in)))
    if R_in[0] <= ONE or semi_clear[0] <= 2 * ONE:
        fail("bottom concentric semicircle curvature or clearance failed")

    V_cert = [(Va_hi, Va_hi), (Vi_hi, Vi_hi), (Va_hi, Va_hi), (Vi_hi, Vi_hi)]

    def eval_arc1(j, w_iv, need_deriv):
        beta = iv_mul(w_iv, alphas_iv[j])
        sb, cb = sincos_iv(beta)
        y = iv_sub(cys_iv[j], iv_mul(r1_iv, cb)) if sgns[j] > 0 else iv_add(cys_iv[j], iv_mul(r1_iv, cb))
        z = iv_add(czs_iv[j], iv_mul(r1_iv, sb))
        if not need_deriv:
            return xs_iv[j], y, z
        r1a = iv_mul(r1_iv, alphas_iv[j])
        dy_dw = iv_mul(r1a, sb) if sgns[j] > 0 else iv_neg(iv_mul(r1a, sb))
        dz_dw = iv_mul(r1a, cb)
        return xs_iv[j], y, z, (0, 0), dy_dw, dz_dw

    cap_leaves = 0
    for j in range(4):
        for k in range(4):
            # Arc1(j) vs Body(k)
            stack = [(0, ONE, 0, cap_u_hi * ONE, 0)]
            while stack:
                w0, w1, u0, u1, dep = stack.pop()
                if j == k:
                    s_max = iv_add(iv_mul(r1_iv, iv_mul((ONE - w0, ONE - w0), alphas_iv[j])), iv_mul(V_cert[j], (u1, u1)))
                    if s_max[1] < PI_IV[0]:
                        cap_leaves += 1
                        continue
                Ax, Ay, Az = eval_arc1(j, (w0, w1), False)
                Bx, By, Bz = sh.eval_strand_xyz(k, (u0, u1), False, scaled=True)
                d2_lo = iv_add(iv_add(iv_sq(iv_sub(Ax, Bx)), iv_sq(iv_sub(Ay, By))), iv_sq(iv_sub(Az, Bz)))[0]
                if d2_lo <= FOUR_ONE:
                    wm = (w0 + w1) >> 1
                    um = (u0 + u1) >> 1
                    Axm, Aym, Azm = eval_arc1(j, (wm, wm), False)
                    Bxm, Bym, Bzm = sh.eval_strand_xyz(k, (um, um), False, scaled=True)
                    d2m = iv_add(iv_add(iv_sq(iv_sub(Axm, Bxm)), iv_sq(iv_sub(Aym, Bym))), iv_sq(iv_sub(Azm, Bzm)))
                    Axb, Ayb, Azb, _, dAy, dAz = eval_arc1(j, (w0, w1), True)
                    Bxb, Byb, Bzb, dBx, dBy, dBz = sh.eval_strand_xyz(k, (u0, u1), True, scaled=True)
                    dxb = iv_sub(Axb, Bxb)
                    dyb = iv_sub(Ayb, Byb)
                    dzb = iv_sub(Azb, Bzb)
                    gw = iv_scale_int(iv_add(iv_mul(dyb, dAy), iv_mul(dzb, dAz)), 2)
                    gu = iv_scale_int(iv_add(iv_add(iv_mul(dxb, iv_neg(dBx)), iv_mul(dyb, iv_neg(dBy))), iv_mul(dzb, iv_neg(dBz))), 2)
                    hw = max(wm - w0, w1 - wm)
                    hu = max(um - u0, u1 - um)
                    d2_mv = iv_add(d2m, iv_add(iv_mul(gw, (-hw, hw)), iv_mul(gu, (-hu, hu))))
                    if d2_mv[0] > d2_lo:
                        d2_lo = d2_mv[0]
                if d2_lo > FOUR_ONE:
                    cap_leaves += 1
                    continue
                if dep >= 18:
                    fail("Arc1-vs-Body certification failed")
                if (u1 - u0) * (2 if k in (0, 2) else 1) >= (w1 - w0) * 2:
                    um = (u0 + u1) >> 1
                    stack.append((w0, w1, u0, um, dep + 1))
                    stack.append((w0, w1, um, u1, dep + 1))
                else:
                    wm = (w0 + w1) >> 1
                    stack.append((w0, wm, u0, u1, dep + 1))
                    stack.append((wm, w1, u0, u1, dep + 1))

            # Vert(j) vs Body(k)
            dz_span = iv_sub(zbot_iv, z1s_iv[j])
            stack = [(0, ONE, 0, cap_u_hi * ONE, 0)]
            while stack:
                w0, w1, u0, u1, dep = stack.pop()
                z_iv = iv_add(z1s_iv[j], iv_mul((w0, w1), dz_span))
                if j == k:
                    s_max = iv_add(iv_add(iv_mul(r1_iv, alphas_iv[j]), iv_sub(z1s_iv[j], z_iv)), iv_mul(V_cert[j], (u1, u1)))
                    if s_max[1] < PI_IV[0]:
                        cap_leaves += 1
                        continue
                Bx, By, Bz = sh.eval_strand_xyz(k, (u0, u1), False, scaled=True)
                d2 = iv_add(iv_add(iv_sq(iv_sub(xs_iv[j], Bx)), iv_sq(iv_sub(y1s_iv[j], By))), iv_sq(iv_sub(z_iv, Bz)))
                if d2[0] > FOUR_ONE:
                    cap_leaves += 1
                    continue
                if dep >= 18:
                    fail("Vert-vs-Body certification failed")
                if (u1 - u0) >= (w1 - w0):
                    um = (u0 + u1) >> 1
                    stack.append((w0, w1, u0, um, dep + 1))
                    stack.append((w0, w1, um, u1, dep + 1))
                else:
                    wm = (w0 + w1) >> 1
                    stack.append((w0, wm, u0, u1, dep + 1))
                    stack.append((wm, w1, u0, u1, dep + 1))

    # ---------------- PILLAR 4: Exact 196-Crossing Braid Word + SL(2,Z) + Fox Matrix ----------------
    proj = cert.get("braid_proj")
    if not isinstance(proj, list) or len(proj) != 2:
        fail("braid_proj must be [a, b]")
    p_a = require_int(proj[0], "braid_proj[0]")
    p_b = require_int(proj[1], "braid_proj[1]")
    if p_a * p_a + p_b * p_b == 0:
        fail("braid_proj must be nonzero")
    Z_DEN = require_int(cert.get("Z_DEN"), "Z_DEN")
    U_HINT_DEN = require_int(cert.get("U_HINT_DEN"), "U_HINT_DEN")
    if Z_DEN <= 0 or U_HINT_DEN <= 0:
        fail("Z_DEN and U_HINT_DEN must be positive")
    brackets = cert.get("crossing_brackets")
    if not isinstance(brackets, list) or not brackets:
        fail("crossing_brackets must be non-empty list")

    Z_TOP_IV = iv_mul(TWO_PI_IV, sh.h_iv)
    U_MAX_HI = sh.N * TWO_PI_IV[1]

    def eval_F_mvf(sidx, u_iv):
        u0, u1 = u_iv
        if u1 - u0 <= (ONE >> 22):
            return sh.eval_FGZ(sidx, u_iv, p_a, p_b, False)[0]
        um = (u0 + u1) >> 1
        rad = max(um - u0, u1 - um)
        Fm, _, _ = sh.eval_FGZ(sidx, (um, um), p_a, p_b, False)
        _, _, _, dF, _ = sh.eval_FGZ(sidx, u_iv, p_a, p_b, True)
        return iv_add(Fm, iv_mul(dF, (-rad, rad)))

    def invert_Z_newton(sidx, z_iv, lo_init, hi_init):
        tol = ONE >> 24

        def solve_pt(z_tgt, lo, hi, want_lo):
            if want_lo and z_tgt <= 0:
                return 0
            u = (lo + hi) >> 1
            for _ in range(6):
                _, _, zu, _, dzu = sh.eval_FGZ(sidx, (u, u), p_a, p_b, True)
                if zu[1] <= z_tgt and u > lo:
                    lo = u
                if zu[0] >= z_tgt and u < hi:
                    hi = u
                if hi - lo <= tol:
                    break
                zm_mid = (zu[0] + zu[1]) >> 1
                dz_mid = (dzu[0] + dzu[1]) >> 1
                if dz_mid > (ONE >> 20):
                    step = ((z_tgt - zm_mid) << BITS) // dz_mid
                    un = u + step
                    if lo < un < hi:
                        u = un
                        continue
                u = (lo + hi) >> 1
            if hi - lo > tol:
                ul_try = max(lo, u - tol)
                uh_try = min(hi, u + tol)
                if sh.eval_FGZ(sidx, (ul_try, ul_try), p_a, p_b, False)[2][1] <= z_tgt:
                    lo = ul_try
                if sh.eval_FGZ(sidx, (uh_try, uh_try), p_a, p_b, False)[2][0] >= z_tgt:
                    hi = uh_try
            for _ in range(52):
                if hi - lo <= tol:
                    break
                mid = (lo + hi) >> 1
                zm = sh.eval_FGZ(sidx, (mid, mid), p_a, p_b, False)[2]
                if zm[1] <= z_tgt:
                    lo = mid
                elif zm[0] >= z_tgt:
                    hi = mid
                else:
                    break
            return lo if want_lo else hi

        ul = solve_pt(z_iv[0], lo_init, hi_init, True)
        uh = solve_pt(z_iv[1], ul, hi_init, False)
        return (ul, uh)

    def verify_u_hint(sidx, z_iv, hint_pair, u_min_bound):
        if not isinstance(hint_pair, list) or len(hint_pair) != 2:
            fail("malformed u_hint pair")
        ua_n = require_int(hint_pair[0], "u_hint[0]")
        ub_n = require_int(hint_pair[1], "u_hint[1]")
        if ua_n < 0 or ub_n < ua_n:
            fail("invalid u_hint ordering")
        ua = iv_from_frac(ua_n, U_HINT_DEN)[0]
        ub = iv_from_frac(ub_n, U_HINT_DEN)[1]
        if ub > U_MAX_HI + ONE:
            fail("u_hint exceeds block range")
        # Rigorously verify Z(ua).hi <= z_iv[0] and Z(ub).lo >= z_iv[1]!
        # Since Z'(u) > 0 everywhere (Pillar 1), this proves Z^{-1}(z_iv) subset [ua, ub]!
        z_at_a = sh.eval_FGZ(sidx, (ua, ua), p_a, p_b, False)[2]
        z_at_b = sh.eval_FGZ(sidx, (ub, ub), p_a, p_b, False)[2]
        if z_at_a[1] > z_iv[0] or z_at_b[0] < z_iv[1]:
            fail("u_hint failed strict Z-inversion containment")
        if ub < u_min_bound:
            fail("u_hint non-monotone across crossings")
        return (ua, ub)

    def certify_empty_slab(z0_iv, z1_iv, u0_all, u1_all, cur_order):
        stack = [(z0_iv, z1_iv, u0_all, u1_all, 0)]
        leaves = 0
        while stack:
            za, zb, ua, ub, dep = stack.pop()
            Fs = [eval_F_mvf(s, (ua[s][0], ub[s][1])) for s in range(4)]
            ok = True
            for k in range(3):
                if not (Fs[cur_order[k]][1] < Fs[cur_order[k + 1]][0]):
                    ok = False
                    break
            if ok:
                leaves += 1
                continue
            if dep >= 24:
                fail("empty slab crossing-free certification exceeded depth 24")
            zm_v = (za[0] + zb[1]) >> 1
            zm = (zm_v, zm_v)
            um = [invert_Z_newton(s, zm, ua[s][0], ub[s][1]) for s in range(4)]
            stack.append((za, zm, ua, um, dep + 1))
            stack.append((zm, zb, um, ub, dep + 1))
        return leaves

    F0 = [sh.eval_FGZ(s, (0, 0), p_a, p_b, False)[0] for s in range(4)]
    for k in range(3):
        if not (F0[k][1] < F0[k + 1][0]):
            fail("initial strand F-ordering at z=0 failed")
    order = [0, 1, 2, 3]
    word = []
    tot_slab_leaves = 0
    prev_z = (0, 0)
    prev_u = [(0, 0)] * 4
    prev_zhi_n = 0

    for b_idx, item in enumerate(brackets):
        if not isinstance(item, dict):
            fail("invalid bracket entry")
        zlo_n = require_int(item.get("z_lo_n"), "z_lo_n")
        zhi_n = require_int(item.get("z_hi_n"), "z_hi_n")
        s1 = require_int(item.get("s1"), "s1")
        s2 = require_int(item.get("s2"), "s2")
        if zlo_n <= prev_zhi_n or zhi_n <= zlo_n:
            fail("crossing brackets not strictly increasing in Z")
        if s1 not in (0, 1, 2, 3) or s2 not in (0, 1, 2, 3) or s1 == s2:
            fail("invalid strand indices in bracket")
        z_lo = iv_from_frac(zlo_n, Z_DEN)
        z_hi = iv_from_frac(zhi_n, Z_DEN)
        if z_hi[1] >= Z_TOP_IV[0]:
            fail("crossing bracket exceeds Z_top")
        uh_lo = item.get("u_at_lo")
        uh_hi = item.get("u_at_hi")
        if not isinstance(uh_lo, list) or len(uh_lo) != 4 or not isinstance(uh_hi, list) or len(uh_hi) != 4:
            fail("u_at_lo / u_at_hi must have 4 entries")
        u_at_lo = [verify_u_hint(s, z_lo, uh_lo[s], prev_u[s][0]) for s in range(4)]
        u_at_hi = [verify_u_hint(s, z_hi, uh_hi[s], u_at_lo[s][0]) for s in range(4)]

        tot_slab_leaves += certify_empty_slab(prev_z, z_lo, prev_u, u_at_lo, order)
        pi_ = order.index(s1)
        pj_ = order.index(s2)
        if abs(pi_ - pj_) != 1:
            fail("crossing strands not adjacent at bracket " + str(b_idx))
        lo_pos = pi_ if pi_ < pj_ else pj_
        hi_pos = lo_pos + 1
        sL, sR = order[lo_pos], order[hi_pos]
        F_at_lo = [sh.eval_FGZ(s, u_at_lo[s], p_a, p_b, False)[0] for s in range(4)]
        F_at_hi = [sh.eval_FGZ(s, u_at_hi[s], p_a, p_b, False)[0] for s in range(4)]
        if not (F_at_lo[sL][1] < F_at_lo[sR][0] and F_at_hi[sR][1] < F_at_hi[sL][0]):
            fail("crossing sign flip failed at bracket " + str(b_idx))
        u_boxes = [(u_at_lo[s][0], u_at_hi[s][1]) for s in range(4)]
        FG_box = [sh.eval_FGZ(s, u_boxes[s], p_a, p_b, True) for s in range(4)]
        if lo_pos > 0:
            sp = order[lo_pos - 1]
            if not (FG_box[sp][0][1] < FG_box[sL][0][0] and FG_box[sp][0][1] < FG_box[sR][0][0]):
                fail("left isolation failed at bracket " + str(b_idx))
        if hi_pos < 3:
            sn = order[hi_pos + 1]
            if not (FG_box[sL][0][1] < FG_box[sn][0][0] and FG_box[sR][0][1] < FG_box[sn][0][0]):
                fail("right isolation failed at bracket " + str(b_idx))
        if lo_pos == 0:
            if not (FG_box[order[2]][0][1] < FG_box[order[3]][0][0]):
                fail("spectator pair (2,3) isolation failed at bracket " + str(b_idx))
        if hi_pos == 3:
            if not (FG_box[order[0]][0][1] < FG_box[order[1]][0][0]):
                fail("spectator pair (0,1) isolation failed at bracket " + str(b_idx))
        if FG_box[sL][4][0] <= 0 or FG_box[sR][4][0] <= 0:
            fail("dZ not positive in crossing bracket " + str(b_idx))
        diff_slope = iv_sub(iv_div(FG_box[sL][3], FG_box[sL][4]), iv_div(FG_box[sR][3], FG_box[sR][4]))
        if diff_slope[0] <= 0:
            fail("transversality d(F_L - F_R)/dz > 0 failed at bracket " + str(b_idx))
        g_diff = iv_sub(FG_box[sL][1], FG_box[sR][1])
        if g_diff[0] > 0:
            word.append(lo_pos + 1)
        elif g_diff[1] < 0:
            word.append(-(lo_pos + 1))
        else:
            fail("ambiguous over/under sign at bracket " + str(b_idx))
        order[lo_pos], order[hi_pos] = order[hi_pos], order[lo_pos]
        prev_z = z_hi
        prev_u = u_at_hi
        prev_zhi_n = zhi_n

    u_top = [(sh.N * TWO_PI_IV[0], sh.N * TWO_PI_IV[1])] * 4
    tot_slab_leaves += certify_empty_slab(prev_z, Z_TOP_IV, prev_u, u_top, order)
    if order != [0, 1, 2, 3]:
        fail("final braid permutation is not identity [0,1,2,3]")
    if cert.get("expected_word") != word:
        fail("certified braid word does not match expected_word")

    # Exact SL(2, Z) rational-tangle action + 4x4 Fox coloring matrix M
    A = [[1, 0], [0, 1]]
    M = [[1 if r == c else 0 for c in range(4)] for r in range(4)]
    for g in word:
        if g in (1, 3):
            G = [[1, 1], [0, 1]]
        elif g in (-1, -3):
            G = [[1, -1], [0, 1]]
        elif g == 2:
            G = [[1, 0], [-1, 1]]
        elif g == -2:
            G = [[1, 0], [1, 1]]
        else:
            fail("invalid braid generator")
        A = [
            [G[0][0] * A[0][0] + G[0][1] * A[1][0], G[0][0] * A[0][1] + G[0][1] * A[1][1]],
            [G[1][0] * A[0][0] + G[1][1] * A[1][0], G[1][0] * A[0][1] + G[1][1] * A[1][1]],
        ]
        lo = abs(g) - 1
        hi = lo + 1
        if g > 0:
            nlo = [2 * M[lo][c] - M[hi][c] for c in range(4)]
            nhi = M[lo][:]
        else:
            nlo = M[hi][:]
            nhi = [2 * M[hi][c] - M[lo][c] for c in range(4)]
        M[lo] = nlo
        M[hi] = nhi

    if A != [[1, -exp_twists], [0, 1]]:
        fail("SL(2,Z) rational-tangle matrix mismatch")
    v0 = [0, 1, 1, 0]
    Mv0 = [sum(M[r][c] * v0[c] for c in range(4)) for r in range(4)]
    d1 = [Mv0[r] - v0[r] for r in range(4)]
    Md1 = [sum(M[r][c] * d1[c] for c in range(4)) for r in range(4)]
    d2 = [Md1[r] - d1[r] for r in range(4)]
    if d2 != [0, 0, 0, 0]:
        fail("Fox matrix induction (M - I)^2 v0 == 0 failed")
    half_tw = exp_twists // 2
    if d1 != [half_tw, half_tw, -half_tw, -half_tw]:
        fail("Fox matrix (M - I) v0 twist increment mismatch")

    return {
        "bo_ub_fr": bo_ub_fr,
        "claimed_ub": claimed_ub,
        "sota_val": sota_val,
        "body_leaves": body_leaves,
        "cap_leaves": cap_leaves,
        "slab_leaves": tot_slab_leaves,
        "n_crossings": len(word),
        "twists": exp_twists,
        "min_xgap_fr": Fraction(min_xgap, ONE),
        "semi_clear_fr": Fraction(semi_clear[0], ONE),
        "ztail_fr": Fraction(ztail_iv[0], ONE),
        "body_min_d2_fr": Fraction(body_min_d2, ONE),
    }


# ---------------- 22 Built-In Negative Controls ----------------

def expect_fail(fn, label):
    try:
        fn()
    except VerificationError:
        return True
    fail("negative control FAILED to reject: " + label)


def run_negative_controls(cert):
    n_passed = 0
    # NC01-NC06: Strict RFC-8259 JSON parser
    expect_fail(lambda: parse_strict_json(b'{"x": 1.25}'), "NC01_float")
    n_passed += 1
    expect_fail(lambda: parse_strict_json(b'{"x": 1e5}'), "NC02_exp")
    n_passed += 1
    expect_fail(lambda: parse_strict_json(b'{"a":1,"a":2}'), "NC03_dup")
    n_passed += 1
    expect_fail(lambda: parse_strict_json(b'{"a":1} junk'), "NC04_trailing")
    n_passed += 1
    expect_fail(lambda: parse_strict_json(b'{"a":"\x01"}'), "NC05_ctrl")
    n_passed += 1
    expect_fail(lambda: parse_strict_json(b'{"a":00}'), "NC06_leadzero")
    n_passed += 1

    # NC07-NC11: Metadata, SOTA pin, interval arithmetic errors
    bad = dict(cert)
    bad["schema_version"] = "bad_schema"
    expect_fail(lambda: verify_cert_object(bad), "NC07_schema")
    n_passed += 1

    bad = dict(cert)
    bad["unconditional"] = False
    expect_fail(lambda: verify_cert_object(bad), "NC08_uncond")
    n_passed += 1

    bad = dict(cert)
    bad["sota_reference"] = dict(cert["sota_reference"])
    bad["sota_reference"]["competing_open_prs"] = 2
    expect_fail(lambda: verify_cert_object(bad), "NC09_sota_pin")
    n_passed += 1

    bad = dict(cert)
    bad["claimed_bound_exact"] = [706712445, 100000000]
    expect_fail(lambda: verify_cert_object(bad), "NC10_not_beating_sota")
    n_passed += 1

    bad = dict(cert)
    bad["interval_bits"] = 64
    expect_fail(lambda: verify_cert_object(bad), "NC11_bits")
    n_passed += 1

    # NC12: Curvature violation (shrink lam -> 9/10 makes kappa > 1 immediately in Pillar 1!)
    bad = dict(cert)
    bad["lam_exact"] = [9, 10]
    expect_fail(lambda: verify_cert_object(bad), "NC12_curvature")
    n_passed += 1

    # NC13: Claimed bound too aggressive (7060/1000 fails Pillar 1!)
    bad = dict(cert)
    bad["claimed_bound_exact"] = [7060, 1000]
    expect_fail(lambda: verify_cert_object(bad), "NC13_bound_fail")
    n_passed += 1

    # NC14: Short-arc self-collision cutoff too large (outer_dlo = 2/1 -> 2*Va > pi fails Pillar 1!)
    bad = dict(cert)
    bad["body_outer_self_dlo_exact"] = [2, 1]
    expect_fail(lambda: verify_cert_object(bad), "NC14_short_arc")
    n_passed += 1

    # NC15: Vertical tail delta_tail = 4 too small (< 2 separation fails Pillar 1!)
    bad = dict(cert)
    bad["body_delta_tail_int"] = 4
    expect_fail(lambda: verify_cert_object(bad), "NC15_ztail")
    n_passed += 1

    # NC16: Wrong expected_block_twists
    bad = dict(cert)
    bad["expected_block_twists"] = 149
    expect_fail(lambda: verify_cert_object(bad), "NC16_twists")
    n_passed += 1

    # NC17: Cap radius r1 <= 1 (violates curvature < 1!)
    bad = dict(cert)
    bad["cap_r1_exact"] = [1, 1]
    expect_fail(lambda: verify_cert_object(bad), "NC17_cap_r1")
    n_passed += 1

    # NC18: Cap z_bot >= -2
    bad = dict(cert)
    bad["cap_z_bot_exact"] = [-19, 10]
    expect_fail(lambda: verify_cert_object(bad), "NC18_cap_zbot")
    n_passed += 1

    # NC19: Interval division by interval containing zero
    expect_fail(lambda: iv_div((ONE, ONE), (-1, 1)), "NC19_div_zero")
    n_passed += 1

    # NC20: Interval sqrt of negative interval
    expect_fail(lambda: iv_sqrt((-1, ONE)), "NC20_neg_sqrt")
    n_passed += 1

    # NC21: SuperhelixCert coefficient array length mismatch
    bad = dict(cert)
    bad["pa_n"] = cert["pa_n"][:-1]
    expect_fail(lambda: SuperhelixCert(bad), "NC21_coeff_len")
    n_passed += 1

    # NC22: Tampered u_hint (shifted by +10^10 fails strict Z-inversion check!)
    sh_ok = SuperhelixCert(cert)
    b0 = cert["crossing_brackets"][0]
    z_lo0 = iv_from_frac(b0["z_lo_n"], cert["Z_DEN"])
    bad_ua = iv_from_frac(b0["u_at_lo"][0][0] + 10**10, cert["U_HINT_DEN"])[0]
    z_bad = sh_ok.eval_FGZ(0, (bad_ua, bad_ua), cert["braid_proj"][0], cert["braid_proj"][1], False)[2]
    if z_bad[1] <= z_lo0[0]:
        fail("NC22_bad_u_hint unexpectedly satisfied containment")
    n_passed += 1

    bad = dict(cert)
    bad["body_delta_tail_int"] = 8 * (2 ** 48) + 9
    expect_fail(lambda: validate_numeric_domains(bad), "NC23_delta_tail_overflow")
    n_passed += 1

    bad = dict(cert)
    bad["cap_u_hi_int"] = 8 * (2 ** 48) + 10
    expect_fail(lambda: validate_numeric_domains(bad), "NC24_cap_u_overflow")
    n_passed += 1

    return n_passed


def main():
    if len(sys.argv) != 2:
        sys.stdout.write("REJECTED: usage: verify_c22b_ub_independent.py <cert.json>\n")
        return 1
    try:
        raw = Path(sys.argv[1]).read_bytes()
        cert_sha = sha256_hex(raw)
        cert = parse_strict_json(raw)
        res = verify_cert_object(cert)
        n_nc = run_negative_controls(cert)
        lines = [
            "WR89_C22B_UB_CERTIFIED",
            "CERT_SHA256=" + cert_sha,
            "SOTA_REF_SHA256=" + EXPECTED_SOTA_SHA256,
            "UNCONDITIONAL=true",
            "INTERVAL_BITS=" + str(BITS),
            "SUPERHELIX_N=" + str(cert["N"]),
            "FOURIER_K_ORD=" + str(cert["K_ORD"]),
            "BLOCK_TWISTS=" + str(res["twists"]),
            "KNOT_FAMILY=T(2," + str(res["twists"]) + "n+1)",
            "CERTIFIED_UB_DEC12=" + fmt_dec_up(res["bo_ub_fr"], 12),
            "CLAIMED_UB_EXACT=" + str(res["claimed_ub"].numerator) + "/" + str(res["claimed_ub"].denominator),
            "SOTA_UB_EXACT=" + str(res["sota_val"].numerator) + "/" + str(res["sota_val"].denominator),
            "MARGIN_BELOW_SOTA_DEC12=" + fmt_dec_dn(res["sota_val"] - res["bo_ub_fr"], 12),
            "BODY_QUADTREE_LEAVES=" + str(res["body_leaves"]),
            "BODY_MIN_D2_DEC9=" + fmt_dec_dn(res["body_min_d2_fr"], 9),
            "CAP_INTERFACE_LEAVES=" + str(res["cap_leaves"]),
            "CAP_MIN_XGAP_DEC9=" + fmt_dec_dn(res["min_xgap_fr"], 9),
            "CAP_SEMI_CLEAR_DEC9=" + fmt_dec_dn(res["semi_clear_fr"], 9),
            "VERTICAL_TAIL_DEC9=" + fmt_dec_dn(res["ztail_fr"], 9),
            "BRAID_CROSSINGS=" + str(res["n_crossings"]),
            "BRAID_SLAB_LEAVES=" + str(res["slab_leaves"]),
            "SL2Z_MATRIX=[[1,-" + str(res["twists"]) + "],[0,1]]",
            "FOX_NILPOTENCY_CHECK=PASS",
            "NEGATIVE_CONTROLS_PASSED=" + str(n_nc) + "/24",
            "STATUS=VERIFIED_PASS",
        ]
        sys.stdout.write("\n".join(lines) + "\n")
        return 0
    except VerificationError as exc:
        sys.stdout.write("REJECTED: " + str(exc) + "\n")
        return 1
    except Exception as exc:
        sys.stdout.write("REJECTED: unexpected_error: " + type(exc).__name__ + ": " + str(exc) + "\n")
        return 1


if __name__ == "__main__":
    sys.exit(main())
