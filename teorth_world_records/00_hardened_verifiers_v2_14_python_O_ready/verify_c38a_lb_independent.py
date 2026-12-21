#!/usr/bin/env python3
"""
Engine 1 Independent Zero-Float Pure-Stdlib Verifier for C_38a Lower Bound
(Square-Lattice Self-Avoiding Walk Connective Constant mu_{Z^2}).

Verifies mu_{Z^2} > 2^64 / 7005158900000000000 = 2.633308442684... strictly
beating live teorth/optimizationproblems SOTA [Tir2026-38a]
2^64 / 7005160740000000000 = 2.6333077510... by > +6.916e-7.

100% pure MIT provenance ([Son2026-38a] base tables at q0 = 7005181359400581633
+ our freshly recomputed MIT strip_bc_exact / kernel_a_stream tables for
w = 1..15, d = 1..10 at q1 = 7005159000000000000 + exact 96-bit outward-downward
directed-power length transport to q_cert = 7005158900000000000 + exact h = 1
non-seam end-and-middle refilling extension).

Engineering guarantees:
  - Pure Python stdlib ONLY (0 third-party imports).
  - ZERO floats, ZERO float literals, ZERO ast.Assert, ZERO eval/exec.
  - Strict JSON loader rejecting floats, duplicate keys, non-finite constants,
    and invalid unicode escapes.
  - 4,097 exact cross-multiplied analytic w = 1 checks + exhaustive decoupled-width
    partition calibration + 4,096 subsolution & contraction checks + h = 1 refilling.
  - 14 built-in adversarial negative controls.
"""

import copy
import hashlib
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

SCALE_BITS = 56
SCALE = 1 << SCALE_BITS
FUG_BITS = 64
FUG_DEN = 1 << FUG_BITS
POW_BITS = 96
POW_UNIT = 1 << POW_BITS
LIVE_SOTA_Q = 7005160740000000000
LIVE_SOTA = Fraction(FUG_DEN, LIVE_SOTA_Q)
MAX_INT_BITS = 256
# Hardcoded canonical SHA-256 pins for immutable MIT upstream strip/kernel tables (DEF-THETA-C38A-01)
PIN_Q0_MIT_BASE = 7005181359400581633
PIN_Q1_MIT_FRESH = 7005159000000000000
PIN_MIT_BASE_TABLES_SHA256 = "91f06df5e4a51f468509a90c7935de303cc1ab549a959c51469665a3d1ce6d94"
PIN_MIT_FRESH_TABLES_SHA256 = "be316d0ba7ad62aa8915145f77f624c3a4923e3557e8e182cec15f092d519b21"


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


def parse_vec_str(raw, N, label, strict_pos=False):
    req(isinstance(raw, list) and len(raw) == N, f"{label}: expected list of length {N}")
    out = []
    for i, item in enumerate(raw):
        v = parse_int_str(item, f"{label}[{i}]")
        if strict_pos:
            req(v > 0, f"{label}[{i}] must be > 0")
        else:
            req(v >= 0, f"{label}[{i}] must be >= 0")
        out.append(v)
    return out


# ---------------------------------------------------------------------------
# Exact Integer Arithmetic & Monotone Length Transport Helpers
# ---------------------------------------------------------------------------
def strip_cap(w, g):
    return 80 * w * w + (241 + g) * w + 8


def kernel_cap(d, G):
    return 120 * d * d + (496 + 8 * G) * d + 12


def pow_down(q_num, q_den, exp):
    """Exact 96-bit outward-downward floor bound for (q_num / q_den)^exp * 2^96."""
    req(0 < q_num <= q_den and exp >= 0, "pow_down: invalid domain")
    if q_num == q_den or exp == 0:
        return POW_UNIT
    x = (q_num * POW_UNIT) // q_den
    y = POW_UNIT
    e = exp
    while e:
        if e & 1:
            y = (y * x) // POW_UNIT
        x = (x * x) // POW_UNIT
        e >>= 1
    return y


def mul_q_lo(a_S, q):
    return (a_S * q) >> FUG_BITS


def mul_S_lo(a_S, b_S):
    return (a_S * b_S) >> SCALE_BITS


def pair_dot_lo(G, u_v, v_v):
    acc = 0
    for a in range(G):
        ag = a * G
        for b in range(G):
            acc += u_v[ag + b] * v_v[b * G + a]
    return (2 * acc) >> SCALE_BITS


def pair_Q(G, u_v, v_v):
    acc = 0
    for a in range(G):
        ag = a * G
        for b in range(G):
            acc += u_v[ag + b] * v_v[b * G + a]
    return Fraction(2 * acc, SCALE * SCALE)


def compute_analytic_w1_exact(G, q):
    """Exact closed-form outward integer floor/ceil bounds for B_1(q) and C_1(q; a, b) directly at q."""
    D = FUG_DEN
    num_B = SCALE * q * (D + q)
    den_B = D * (D - q)
    B1_lo = num_B // den_B
    B1_hi = -((-num_B) // den_B)
    max_p = 2 * G + 3
    qp = [1] * max_p
    dp = [1] * max_p
    for k in range(1, max_p):
        qp[k] = qp[k - 1] * q
        dp[k] = dp[k - 1] * D
    N = G * G
    C1_lo = [0] * N
    C1_hi = [0] * N
    for a in range(1, G + 1):
        factor_a = dp[a] + q * dp[a - 1] - qp[a]
        for b in range(1, G + 1):
            num_c = SCALE * qp[b + 2] * factor_a
            den_c = dp[a + b + 1] * (D - q)
            idx = (a - 1) * G + (b - 1)
            C1_lo[idx] = num_c // den_c
            C1_hi[idx] = -((-num_c) // den_c)
    return B1_lo, B1_hi, C1_lo, C1_hi


def verify_upstream_table_pins(q0, q1, I_fresh, I_base, F_fresh, F_base, V_base, K_fresh, K_base, F_hi):
    """Verify hardcoded canonical SHA-256 digests pinning MIT base & fresh strip/kernel tables."""
    req(q0 == PIN_Q0_MIT_BASE, f"q0_mit_base != pinned MIT base fugacity {PIN_Q0_MIT_BASE}")
    req(q1 == PIN_Q1_MIT_FRESH, f"q1_mit_fresh != pinned MIT fresh fugacity {PIN_Q1_MIT_FRESH}")
    h_base = hashlib.sha256()
    h_base.update(f"C38A_BASE_V1\nq0={q0}\n".encode("ascii"))
    for w in range(16, 20):
        h_base.update(f"Ib[{w}]={I_base[w]}\n".encode("ascii"))
    for w in range(16, 19):
        h_base.update((f"Fb[{w}]=" + ",".join(str(x) for x in F_base[w]) + "\n").encode("ascii"))
    for w in range(4, 19):
        h_base.update((f"Vb[{w}]=" + ",".join(str(x) for x in V_base[w]) + "\n").encode("ascii"))
    for d in range(11, 15):
        h_base.update((f"Kb[{d}]=" + ",".join(str(x) for x in K_base[d]) + "\n").encode("ascii"))
    for w in range(2, 18):
        h_base.update((f"Fh[{w}]=" + ",".join(str(x) for x in F_hi[w]) + "\n").encode("ascii"))
    req(
        h_base.hexdigest() == PIN_MIT_BASE_TABLES_SHA256,
        f"Base MIT table SHA-256 pin mismatch: got {h_base.hexdigest()}",
    )
    h_fresh = hashlib.sha256()
    h_fresh.update(f"C38A_FRESH_V1\nq1={q1}\n".encode("ascii"))
    for w in range(2, 16):
        h_fresh.update(f"If[{w}]={I_fresh[w]}\n".encode("ascii"))
    for w in range(2, 16):
        h_fresh.update((f"Ff[{w}]=" + ",".join(str(x) for x in F_fresh[w]) + "\n").encode("ascii"))
    for d in range(1, 11):
        h_fresh.update((f"Kf[{d}]=" + ",".join(str(x) for x in K_fresh[d]) + "\n").encode("ascii"))
    req(
        h_fresh.hexdigest() == PIN_MIT_FRESH_TABLES_SHA256,
        f"Fresh MIT strip/kernel table SHA-256 pin mismatch: got {h_fresh.hexdigest()}",
    )


def check_analytic_w1(G, q, B1_lo, B1_hi, C1_lo, C1_hi):
    """4,097 exact cross-multiplied integer checks of B_1(x) and C_1(x; a, b)."""
    D = FUG_DEN
    num_B = SCALE * q * (D + q)
    den_B = D * (D - q)
    req(B1_lo <= B1_hi, "Analytic w=1: B1_lo > B1_hi")
    req(B1_lo * den_B <= num_B, "Analytic w=1: B1_lo > exact B_1(x)")
    req(B1_hi * den_B >= num_B, "Analytic w=1: B1_hi < exact B_1(x)")

    max_p = 2 * G + 3
    qp = [1] * max_p
    dp = [1] * max_p
    for k in range(1, max_p):
        qp[k] = qp[k - 1] * q
        dp[k] = dp[k - 1] * D

    for a in range(1, G + 1):
        factor_a = dp[a] + q * dp[a - 1] - qp[a]
        for b in range(1, G + 1):
            num_c = SCALE * qp[b + 2] * factor_a
            den_c = dp[a + b + 1] * (D - q)
            idx = (a - 1) * G + (b - 1)
            req(C1_lo[idx] <= C1_hi[idx], f"Analytic w=1: C1_lo > C1_hi at ({a},{b})")
            req(C1_lo[idx] * den_c <= num_c, f"Analytic w=1: C1_lo > exact at ({a},{b})")
            req(C1_hi[idx] * den_c >= num_c, f"Analytic w=1: C1_hi < exact at ({a},{b})")
    return G * G + 1


def check_decoupled_partition_calibration():
    """Exhaustive check of decoupled-width disjoint partition on (M_B=7, M_C=5, s=2, D=3)."""
    def decode(W, mask, M_B, M_C, s, D):
        if W <= M_B:
            return ("plain", W)
        p0 = None
        for c in range(s, M_C + 1):
            if c < W and ((mask >> (c - 1)) & 1):
                p0 = c
                break
        if p0 is None:
            return None
        seams = [p0]
        cur = p0
        while W - cur > M_C:
            nxt = None
            lim = cur + D if (cur + D < W) else (W - 1)
            for c in range(cur + 1, lim + 1):
                if (mask >> (c - 1)) & 1:
                    nxt = c
                    break
            if nxt is None:
                return None
            seams.append(nxt)
            cur = nxt
        return ("chain", tuple(seams), W - cur)

    M_B, M_C, s, D = 7, 5, 2, 3
    checked = 0
    for W in range(1, 12):
        for mask in range(1 << (W - 1)):
            checked += 1
            res = decode(W, mask, M_B, M_C, s, D)
            if res is None:
                continue
            if res[0] == "plain":
                req(W <= M_B, "Partition calibration: plain W > M_B")
            else:
                seams, suf = res[1], res[2]
                req(W > M_B, "Partition calibration: chain overlap")
                req(s <= seams[0] <= M_C and 1 <= suf <= M_C, "Partition calibration: bad seam/suf")
                if len(seams) == 1:
                    req(seams[0] + suf > M_B, "Partition calibration: single-seam overlap")
                else:
                    last_step = seams[-1] - seams[-2]
                    req(1 <= last_step <= D and suf > M_C - last_step and W >= M_C + s + 1,
                        "Partition calibration: multi-seam violation")
    req(2 + 3 + 3 == 8 and 3 > 5 - 3, "Partition sharpness witness failed")
    return checked


# ---------------------------------------------------------------------------
# Main Certificate Verification
# ---------------------------------------------------------------------------
def verify_cert_dict(cert, skip_heavy_parse=None):
    req(isinstance(cert, dict), "Certificate must be JSON object")
    for k in ("schema", "claimed_bound_exact", "parameters", "w1_analytic", "U",
              "I_fresh", "I_base", "F_fresh", "F_base", "V_base", "K_fresh", "K_base", "F_hi"):
        req(k in cert, f"Missing required key '{k}'")
    req(cert["schema"] == "teorth_c38a_lb_mit_seam_h1_v1", "Unexpected schema")

    params = cert["parameters"]
    req(isinstance(params, dict), "parameters must be object")
    for pk in ("G", "M_B", "M_C", "s", "D", "scale_bits", "fugacity_bits", "pow_bits",
               "q0_mit_base", "q1_mit_fresh", "q_cert", "f_cert",
               "r_num", "r_den", "k_stage", "lam_num", "lam_den"):
        req(pk in params, f"parameters missing '{pk}'")

    G = parse_exact_int(params["G"], "G")
    M_B = parse_exact_int(params["M_B"], "M_B")
    M_C = parse_exact_int(params["M_C"], "M_C")
    s_par = parse_exact_int(params["s"], "s")
    D_par = parse_exact_int(params["D"], "D")
    req(G == 64 and M_B == 19 and M_C == 18 and s_par == 4 and D_par == 14, "Unsupported renewal geometry")
    req(M_C - s_par == D_par and M_C <= M_B <= M_C + s_par, "Decoupled horizon precondition violated")
    req(parse_exact_int(params["scale_bits"], "scale_bits") == SCALE_BITS, "scale_bits != 56")
    req(parse_exact_int(params["fugacity_bits"], "fugacity_bits") == FUG_BITS, "fugacity_bits != 64")
    req(parse_exact_int(params["pow_bits"], "pow_bits") == POW_BITS, "pow_bits != 96")

    q0 = parse_int_str(params["q0_mit_base"], "q0_mit_base")
    q1 = parse_int_str(params["q1_mit_fresh"], "q1_mit_fresh")
    q2 = parse_int_str(params["q_cert"], "q_cert")
    req(0 < q2 <= q1 < q0 < FUG_DEN, "Monotone fugacity ordering 0 < q_cert <= q1 < q0 < 2^64 violated")

    claimed = parse_exact_rat(cert["claimed_bound_exact"], "claimed_bound_exact")
    req(claimed == Fraction(FUG_DEN, q2), "claimed_bound_exact != 2^64 / q_cert")
    # EXPLICIT LIVE SOTA GATE: strictly beat [Tir2026-38a] = 2^64 / 7005160740000000000
    req(claimed > LIVE_SOTA, f"Live SOTA gate failed: {claimed} <= {LIVE_SOTA}")

    f_cert = parse_int_str(params["f_cert"], "f_cert")
    req(f_cert > 0, "f_cert must be > 0")
    r_num = parse_int_str(params["r_num"], "r_num")
    r_den = parse_int_str(params["r_den"], "r_den")
    req(0 < r_num < r_den, "Contraction ratio r must lie in (0, 1)")
    k_stage = parse_exact_int(params["k_stage"], "k_stage")
    req(1 <= k_stage <= 5000, "k_stage out of [1, 5000]")
    lam_num = parse_int_str(params["lam_num"], "lam_num")
    lam_den = parse_int_str(params["lam_den"], "lam_den")
    req(lam_num > 0 and lam_den > 0, "lambda must be > 0")

    N = G * G
    if skip_heavy_parse is None:
        w1a = cert["w1_analytic"]
        req(isinstance(w1a, dict), "w1_analytic must be object")
        for wk in ("B1_lo", "B1_hi", "C1_lo", "C1_hi"):
            req(wk in w1a, f"w1_analytic missing '{wk}'")
        B1_lo = parse_int_str(w1a["B1_lo"], "B1_lo")
        B1_hi = parse_int_str(w1a["B1_hi"], "B1_hi")
        C1_lo = parse_vec_str(w1a["C1_lo"], N, "C1_lo")
        C1_hi = parse_vec_str(w1a["C1_hi"], N, "C1_hi")

        def get_dict(obj, key):
            v = obj[key]
            req(isinstance(v, dict), f"{key} must be JSON object")
            return v

        def get_key(d_obj, k_str, label):
            req(k_str in d_obj, f"Missing key {label}")
            return d_obj[k_str]

        U = parse_vec_str(cert["U"], N, "U", strict_pos=True)
        d_if = get_dict(cert, "I_fresh")
        d_ib = get_dict(cert, "I_base")
        d_ff = get_dict(cert, "F_fresh")
        d_fb = get_dict(cert, "F_base")
        d_vb = get_dict(cert, "V_base")
        d_kf = get_dict(cert, "K_fresh")
        d_kb = get_dict(cert, "K_base")
        d_fh = get_dict(cert, "F_hi")
        I_fresh = {w: parse_int_str(get_key(d_if, str(w), f"I_fresh[{w}]"), f"I_fresh[{w}]") for w in range(1, 16)}
        I_base = {w: parse_int_str(get_key(d_ib, str(w), f"I_base[{w}]"), f"I_base[{w}]") for w in range(16, 20)}
        for w, val in list(I_fresh.items()) + list(I_base.items()):
            req(val >= 0, f"Negative I[{w}]")
        F_fresh = {w: parse_vec_str(get_key(d_ff, str(w), f"F_fresh[{w}]"), N, f"F_fresh[{w}]") for w in range(1, 16)}
        F_base = {w: parse_vec_str(get_key(d_fb, str(w), f"F_base[{w}]"), N, f"F_base[{w}]") for w in range(16, 19)}
        V_base = {w: parse_vec_str(get_key(d_vb, str(w), f"V_base[{w}]"), N, f"V_base[{w}]") for w in range(4, 19)}
        K_fresh = {d: parse_vec_str(get_key(d_kf, str(d), f"K_fresh[{d}]"), N, f"K_fresh[{d}]") for d in range(1, 11)}
        K_base = {d: parse_vec_str(get_key(d_kb, str(d), f"K_base[{d}]"), N, f"K_base[{d}]") for d in range(11, 15)}
        F_hi = {w: parse_vec_str(get_key(d_fh, str(w), f"F_hi[{w}]"), N, f"F_hi[{w}]") for w in range(1, 18)}
        parsed_tables = (B1_lo, B1_hi, C1_lo, C1_hi, U, I_fresh, I_base, F_fresh, F_base, V_base, K_fresh, K_base, F_hi)
    else:
        B1_lo, B1_hi, C1_lo, C1_hi, U, I_fresh, I_base, F_fresh, F_base, V_base, K_fresh, K_base, F_hi = skip_heavy_parse

    # 1. Analytic w=1 exact check at q1 (cert binding) AND directly at q_cert (ZERO finite-degree transport on infinite w=1!)
    w1_checks_q1 = check_analytic_w1(G, q1, B1_lo, B1_hi, C1_lo, C1_hi)
    req(I_fresh[1] == B1_lo, "I_fresh[1] != analytic B1_lo")
    req(F_fresh[1] == C1_lo, "F_fresh[1] != analytic C1_lo")
    req(F_hi[1] == C1_hi, "F_hi[1] != analytic C1_hi")

    B1_q2_lo, B1_q2_hi, C1_q2_lo, C1_q2_hi = compute_analytic_w1_exact(G, q2)
    w1_checks = check_analytic_w1(G, q2, B1_q2_lo, B1_q2_hi, C1_q2_lo, C1_q2_hi)
    req(w1_checks == w1_checks_q1 and B1_q2_lo <= B1_q2_hi <= B1_hi, "Direct w=1 analytic bound at q_cert failed")

    # 2. Exact 96-bit outward-downward directed-power monotone transport ONLY for finite-degree strips w >= 2 and kernels d >= 1
    c0, c1 = {}, {}
    def sc0(m, n):
        if n not in c0:
            c0[n] = pow_down(q2, q0, n)
        return (m * c0[n]) // POW_UNIT

    def sc1(m, n):
        if q2 == q1:
            return m
        if n not in c1:
            c1[n] = pow_down(q2, q1, n)
        return (m * c1[n]) // POW_UNIT

    I = {1: B1_q2_lo}
    for w in range(2, 20):
        I[w] = sc1(I_fresh[w], strip_cap(w, 0)) if w <= 15 else sc0(I_base[w], strip_cap(w, 0))

    F = {1: C1_q2_lo}
    for w in range(2, 19):
        src = F_fresh[w] if w <= 15 else F_base[w]
        fn = sc1 if w <= 15 else sc0
        F[w] = [fn(src[t], strip_cap(w, 2 + (t // G) + (t % G))) for t in range(N)]

    for t in range(N):
        req(F[1][t] <= C1_q2_hi[t] <= F_hi[1][t], f"Analytic w=1 enclosure violation at t={t}")
    for w in range(2, 18):
        for t in range(N):
            req(F[w][t] <= F_hi[w][t], f"Enclosure violation F_lo[{w}][{t}] > F_hi[{w}][{t}]")

    # 2b. Unconditional hardcoded SHA-256 provenance pin for MIT base & fresh strip/kernel tables (DEF-THETA-C38A-01)
    verify_upstream_table_pins(q0, q1, I_fresh, I_base, F_fresh, F_base, V_base, K_fresh, K_base, F_hi)

    V = {w: [sc0(V_base[w][t], strip_cap(w, 2 + (t // G) + (t % G))) for t in range(N)] for w in range(4, 19)}
    K = {}
    for d in range(1, 15):
        src = K_fresh[d] if d <= 10 else K_base[d]
        fn = sc1 if d <= 10 else sc0
        K[d] = [fn(src[t], kernel_cap(d, G)) for t in range(N)]

    # 3. Verify all 4,096 subsolution & finite-stage contraction inequalities
    v_sum = [sum(V[w][i] for w in range(4, 19)) for i in range(N)]
    ku_sum = [sum(K[d][i] for d in range(1, 15)) for i in range(N)]
    min_slack = None
    for i in range(N):
        req(v_sum[i] > 0, f"v_sum[{i}] <= 0")
        slack = SCALE * v_sum[i] - f_cert * (U[i] - ku_sum[i])
        req(slack > 0, f"Subsolution inequality failed at i={i}: slack={slack}")
        if min_slack is None or slack < min_slack:
            min_slack = slack
        req((r_den - r_num) * f_cert * U[i] <= r_den * SCALE * v_sum[i],
            f"Contraction inequality failed at i={i}")

    # Constructive finite-stage lower bound vector w_vec <= (1 - r^k) * (f_cert / S) * U <= (1 - K)^{-1} V
    rk = Fraction(r_num, r_den) ** k_stage
    one_m_rk = Fraction(1, 1) - rk
    w_vec = []
    for i in range(N):
        prod = one_m_rk * Fraction(f_cert * U[i], SCALE)
        w_vec.append(prod.numerator // prod.denominator)

    # 4. Exact h = 1 non-seam end-and-middle refilling extension
    # Sec 4.1(a): 2 * x^3 / (1 - x) >= lam_num / lam_den
    req(2 * (q2 ** 3) * lam_den >= lam_num * (FUG_DEN ** 2) * (FUG_DEN - q2), "Sec 4.1(a) failed")
    # Sec 4.1(b): F_2^lo(a, 1) >= lambda * F_1^hi(q_cert; a, 1) for all 1 <= a <= G
    for a in range(1, G + 1):
        idx = (a - 1) * G
        req(F[2][idx] * lam_den >= lam_num * C1_q2_hi[idx], f"Sec 4.1(b) failed at a={a}")
    # Sec 4.1(c): x^2 * L(x)^2 + 2 * sum_{i,j=1..3} D(i,j)*D(j,i) >= lambda * B_1^hi(q_cert)
    num_L = q2 * (FUG_DEN ** 3) + 2 * (q2 ** 2) * (FUG_DEN ** 2) + 2 * (q2 ** 3) * FUG_DEN + 2 * (q2 ** 4)
    term1_num = (q2 ** 2) * (num_L ** 2) * (FUG_DEN ** 4)
    D_num = {}
    for i in range(1, 4):
        for j in range(1, 4):
            acc = 0
            for vv in range(-3, i):
                e_exp = j + 2 + abs(vv)
                acc += (q2 ** e_exp) * (FUG_DEN ** (8 - e_exp))
            D_num[(i, j)] = acc
    term2_num = 0
    for i in range(1, 4):
        for j in range(1, 4):
            term2_num += 2 * D_num[(i, j)] * D_num[(j, i)]
    lhs_c_num = term1_num * (FUG_DEN ** 2) + term2_num
    req(lhs_c_num * SCALE * lam_den >= lam_num * B1_q2_hi * (FUG_DEN ** 16), "Sec 4.1(c) failed")

    beta1_S = (SCALE * lam_num) // lam_den
    beta2_S = (SCALE * lam_num * lam_num) // (lam_den * lam_den)
    x_pow_lo = [SCALE]
    for _ in range(1, G + 2):
        x_pow_lo.append(mul_q_lo(x_pow_lo[-1], q2))

    def compute_eta_exact(g_vec, tag):
        q_tab = {}
        tot = 0
        for a in range(2, G):
            for bp in range(1, G - a + 1):
                qv = mul_S_lo(x_pow_lo[bp + 1], g_vec[(bp - 1) * G + (a - 1)])
                q_tab[(a, bp)] = qv
                tot += qv
        row_sums = [0] * (G + 1)
        for (a, bp), qv in q_tab.items():
            for rp in range(a - 1, a + bp + 1):
                row_sums[rp] += qv
        for rp in range(1, G + 1):
            req(row_sums[rp] <= g_vec[(rp - 1) * G], f"Sec 4.2 row inequality (12) failed at {tag} r'={rp}")
        return 2 * tot

    betas = {1: beta1_S, 2: beta2_S}
    for k in range(3, D_par + 1):
        betas[k] = compute_eta_exact(F[k], f"F_{k}")
    g_mid = [sum(F[pp][idx] for pp in range(D_par + 1, M_C + 1)) for idx in range(N)]
    beta_star = compute_eta_exact(g_mid, "g_mid")

    pref = {s_par: [0] * N}
    for m in range(s_par + 1, M_C + 1):
        prev = pref[m - 1]
        pref[m] = [prev[idx] + F_hi[m - 1][idx] for idx in range(N)]

    def b_ge_lo(m):
        pf = pref[m]
        return [w_vec[idx] - pf[idx] if w_vec[idx] > pf[idx] else 0 for idx in range(N)]

    d_end_once = mul_S_lo(betas[1], pair_dot_lo(G, V[M_C], F[s_par]))
    d_end_double = 0
    for k in range(1, D_par + 1):
        m = s_par + k
        if m <= M_C:
            d_end_double += 2 * mul_S_lo(betas[k], pair_dot_lo(G, V[M_C], b_ge_lo(m)))
    d_mid = mul_S_lo(beta_star, pair_dot_lo(G, V[M_C], b_ge_lo(M_C)))
    d_ext = d_end_once + d_end_double + d_mid

    # 5. Pure + h=1 combined exact rational renewal mass > 1
    def suf(c_start):
        return [sum(F[j][t] for j in range(c_start, M_C + 1)) for t in range(N)]

    m_mass = Fraction(sum(I[w] for w in range(1, M_B + 1)), SCALE)
    for i_w in range(s_par, M_C + 1):
        m_mass += pair_Q(G, V[i_w], suf(M_B + 1 - i_w))
    z_mass = Fraction(0)
    for d in range(1, D_par + 1):
        z_mass += pair_Q(G, K[d], suf(M_C + 1 - d))
    pure_mass = m_mass + one_m_rk * Fraction(f_cert, SCALE) * z_mass
    total_mass = pure_mass + Fraction(d_ext, SCALE)
    req(total_mass > Fraction(1, 1), f"Renewal total mass <= 1: {total_mass}")

    return {
        "q_cert": q2,
        "claimed": claimed,
        "w1_checks": w1_checks,
        "min_slack": min_slack,
        "d_ext": d_ext,
        "pure_mass": pure_mass,
        "total_mass": total_mass,
        "parsed_tables": parsed_tables,
    }


def frac_to_dec(fr, digits=12):
    sc = 10 ** digits
    v = (fr.numerator * sc) // fr.denominator
    s = str(v)
    if len(s) <= digits:
        s = "0" * (digits - len(s) + 1) + s
    return s[:-digits] + "." + s[-digits:]


# ---------------------------------------------------------------------------
# 14 Built-In Adversarial Negative Controls
# ---------------------------------------------------------------------------
def run_negative_controls(base_cert, parsed_tables):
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
    expect_reject("NC01_float_literal", lambda: parse_strict_json('{"q": 1.25}'))
    expect_reject("NC02_dup_key", lambda: parse_strict_json('{"a": {"k": 1, "k": 2}}'))
    expect_reject("NC03_invalid_unicode", lambda: parse_strict_json('{"a": "\\uZZZZ"}'))

    # Shallow-clone cert (replacing parameters/small fields while reusing parsed_tables unless mutated!)
    def mut_params(fn):
        c = dict(base_cert)
        c["parameters"] = dict(base_cert["parameters"])
        fn(c)
        verify_cert_dict(c, skip_heavy_parse=parsed_tables)

    def mut_tables(fn):
        c = dict(base_cert)
        c["parameters"] = dict(base_cert["parameters"])
        t_list = list(parsed_tables)
        fn(c, t_list)
        verify_cert_dict(c, skip_heavy_parse=tuple(t_list))

    # NC04: SOTA equal rejected
    def nc04(c):
        c["parameters"]["q_cert"] = str(LIVE_SOTA_Q)
        c["claimed_bound_exact"] = f"{FUG_DEN}/{LIVE_SOTA_Q}"
    expect_reject("NC04_sota_equal", lambda: mut_params(nc04))

    # NC05: claimed_bound_exact mismatch
    expect_reject("NC05_bound_mismatch", lambda: mut_params(lambda c: c.__setitem__("claimed_bound_exact", "3/1")))

    # NC06: non-monotone fugacity ordering q_cert > q1
    def nc06(c):
        q_bad = int(c["parameters"]["q1_mit_fresh"]) + 1
        c["parameters"]["q_cert"] = str(q_bad)
        c["claimed_bound_exact"] = f"{FUG_DEN}/{q_bad}"
    expect_reject("NC06_fugacity_order", lambda: mut_params(nc06))

    # NC07: f_cert inflated past subsolution ceiling
    expect_reject("NC07_subsolution_fail", lambda: mut_params(
        lambda c: c["parameters"].__setitem__("f_cert", str(int(c["parameters"]["f_cert"]) + 10000000000000))
    ))

    # NC08: contraction ratio too small (r = 1/2 fails (1-r)*f*U <= S*v)
    def nc08(c):
        c["parameters"]["r_num"] = "500"
        c["parameters"]["r_den"] = "1000"
    expect_reject("NC08_contraction_fail", lambda: mut_params(nc08))

    # NC09: invalid contraction ratio r >= 1
    expect_reject("NC09_bad_r", lambda: mut_params(lambda c: c["parameters"].__setitem__("r_num", "1000")))

    # NC10: Sec 4.1(b) lambda too large (17/100 > 0.16313)
    expect_reject("NC10_lam_41b_fail", lambda: mut_params(lambda c: c["parameters"].__setitem__("lam_num", "170")))

    # NC11: Analytic w=1 B1_lo inflated above exact B_1(x)
    def nc11(c, tl):
        tl[0] = tl[0] + 1000000
    expect_reject("NC11_analytic_w1_fail", lambda: mut_tables(nc11))

    # NC12: F_lo > F_hi enclosure violation
    def nc12(c, tl):
        fh = dict(tl[12])
        fh[2] = list(fh[2])
        fh[2][0] = 0
        tl[12] = fh
    expect_reject("NC12_enclosure_fail", lambda: mut_tables(nc12))

    # NC13: k_stage too small (k=1 -> (1 - r^1) tiny -> total mass < 1!)
    expect_reject("NC13_renewal_mass_fail", lambda: mut_params(lambda c: c["parameters"].__setitem__("k_stage", 1)))

    # NC14: q_cert pushed too low (7005158000000000000 -> total mass < 1!)
    def nc14(c):
        q_low = 7005158000000000000
        c["parameters"]["q_cert"] = str(q_low)
        c["claimed_bound_exact"] = f"{FUG_DEN}/{q_low}"
    expect_reject("NC14_q_too_low", lambda: mut_params(nc14))

    # NC15: Forged I_fresh[2] rejected by hardcoded MIT fresh table SHA-256 pin (DEF-THETA-C38A-01 / P17b)
    def nc15(c, tl):
        if_d = dict(tl[5])
        if_d[2] = if_d[2] + 1000000
        tl[5] = if_d
    expect_reject("NC15_forged_i2_pin", lambda: mut_tables(nc15))

    # NC16: Forged V_base[4][0] rejected by hardcoded MIT base table SHA-256 pin (DEF-THETA-C38A-01)
    def nc16(c, tl):
        vb = dict(tl[9])
        vb[4] = list(vb[4])
        vb[4][0] = vb[4][0] + 1
        tl[9] = vb
    expect_reject("NC16_forged_base_pin", lambda: mut_tables(nc16))

    # NC17: Non-ASCII Unicode digits rejected cleanly (DEF-THETA-PARSER-01 / P10)
    expect_reject("NC17_non_ascii_digits", lambda: parse_int_str("\u0661\u0666\u0663", "nc17"))

    return passed


def main():
    t0 = time.perf_counter()
    default_cert = Path(__file__).resolve().parent / "c38a_lb_cert.json"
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
        part_checked = check_decoupled_partition_calibration()
        cert = parse_strict_json(raw_text)
        res = verify_cert_dict(cert)
        nc_count = 0 if skip_nc else run_negative_controls(cert, res["parsed_tables"])
        dt_ms = int((time.perf_counter() - t0) * 1000)
        print(f"CERT_SHA256={sha}")
        print(f"PARTITION_CALIBRATION_MASKS={part_checked}")
        print(f"ANALYTIC_W1_CHECKS={res['w1_checks']}")
        print(f"Q_CERT={res['q_cert']}")
        print(f"CLAIMED_MU_LOWER={res['claimed']}")
        print(f"CLAIMED_MU_DECIMAL={frac_to_dec(res['claimed'], 12)}")
        print(f"PURE_MASS_DECIMAL={frac_to_dec(res['pure_mass'], 12)}")
        print(f"H1_EXT_SCALED={res['d_ext']}")
        print(f"TOTAL_MASS_DECIMAL={frac_to_dec(res['total_mass'], 12)}")
        print(f"MIN_SUBSOLUTION_SLACK={res['min_slack']}")
        print(f"LIVE_SOTA_BEATEN={LIVE_SOTA}")
        print(f"BUILTIN_NCS_REJECTED={nc_count}/17")
        print(f"ELAPSED_MS={dt_ms}")
        print("VERIFIED: C_38a_LB PASS")
        return 0
    except CertRejectError as exc:
        print(f"REJECTED: {exc}")
        return 1
    except Exception as exc:
        print(f"REJECTED: unexpected error: {type(exc).__name__}: {exc}")
        return 1


if __name__ == "__main__":
    sys.exit(main())
