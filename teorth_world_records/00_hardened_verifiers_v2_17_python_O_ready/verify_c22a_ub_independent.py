"""
Engine 1 Independent Zero-Float Verifier for WR #64: C_22a UB (Tight Knot Constant).
100% pure Python stdlib, ZERO float literals, ZERO float(), ZERO ast.Assert, ZERO external deps.
Independently verifies:
  1. Strict JSON parsing (rejects duplicate keys at any nesting level, JSON floats, NaN/Inf).
  2. Exact integer bounds (rejects bool, non-int, |v| >= 2^63).
  3. Exact integer polynomial construction of G, lam, p, B, U, L, X, K, exact divisibility (1-u)|K, E, W.
  4. All 6 exact integer Bernstein geometry checks:
     G > 0, lam > 0, p > 0, E > 0 on [0,1]^2; B and U have no common zero on [0,1]^2;
     U(u, 0) has a unique simple root on [0,1] (U(0,0)>0, U(1,0)<0, exact Bernstein variation = 1).
  5. Exact Fejer-1 degree sufficiency (Nu >= deg_u + 1, 2*Ns >= deg_s + 2) + exact Machin pi +
     exact alternating Taylor cosine enclosures + exact scaled-integer (S = 2^160) quadrature with
     rigorous Markov/interval perturbation propagation -> exact rational I_lb <= I.
  6. Exact rational Wallis volume integral V_tilde_hi >= V_tilde and exact rational check
     96 * pi_hi * V_tilde_hi^4 < B^4 * I_lb^3 for B = 8568889/1000000 (< live SOTA [Gu2026] 8.568893*).
  7. 12 built-in adversarial negative controls (all must raise CertRejectError).
"""
import copy
import json
import math
import operator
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


def parse_exact_int(val, name: str, lo: int = INT64_MIN, hi: int = INT64_MAX) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise CertRejectError(f"Field {name} must be exact int, got {type(val).__name__}")
    if val < lo or val > hi:
        raise CertRejectError(f"Field {name}={val} out of exact Int64 range [{lo}, {hi}]")
    return val


def parse_exact_rat(val, name: str) -> Fraction:
    if not isinstance(val, str) or not val:
        raise CertRejectError(f"Field {name} must be rational string")
    if any(ch in val for ch in (".", "e", "E", " ")):
        raise CertRejectError(f"Field {name} contains forbidden float/space syntax: {val!r}")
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
    raise CertRejectError(f"Malformed rational string {name}: {val!r}")


# =====================================================================
# Exact Integer Polynomial Algebra (Chebyshev on [0,1] -> Power -> Bernstein)
# =====================================================================
def cheb_u_polys(max_deg: int):
    """Exact integer power-basis coefficients of T_k(2u - 1) for k = 0..max_deg."""
    polys = [[1]]
    if max_deg >= 1:
        polys.append([-1, 2])
    for k in range(1, max_deg):
        prev = polys[k]
        prev2 = polys[k - 1]
        cur = [0] * (k + 2)
        for i, c in enumerate(prev):
            cur[i] -= 2 * c
            cur[i + 1] += 4 * c
        for i, c in enumerate(prev2):
            cur[i] -= c
        polys.append(cur)
    return polys


def cheb_to_power_1d(coeffs):
    n = len(coeffs) - 1
    T = cheb_u_polys(n)
    out = [0] * (n + 1)
    for k, ck in enumerate(coeffs):
        if ck:
            tk = T[k]
            for i, v in enumerate(tk):
                out[i] += ck * v
    return out


def cheb_to_power_2d(mat):
    nu = len(mat) - 1
    nw = len(mat[0]) - 1
    Tu = cheb_u_polys(nu)
    Tw = cheb_u_polys(nw)
    out = [[0] * (nw + 1) for _ in range(nu + 1)]
    for i in range(nu + 1):
        ti = Tu[i]
        row = mat[i]
        for j in range(nw + 1):
            cij = row[j]
            if cij:
                tj = Tw[j]
                for iu, vu in enumerate(ti):
                    if vu:
                        cu = cij * vu
                        o_row = out[iu]
                        for iw, vw in enumerate(tj):
                            if vw:
                                o_row[iw] += cu * vw
    return out


def p2_trim(A):
    nu = len(A) - 1
    while nu > 0 and all(v == 0 for v in A[nu]):
        nu -= 1
    nw = len(A[0]) - 1
    while nw > 0 and all(A[i][nw] == 0 for i in range(nu + 1)):
        nw -= 1
    return [A[i][: nw + 1] for i in range(nu + 1)]


def p2_reduce(A, d: int):
    g = d
    for row in A:
        for v in row:
            if v:
                g = math.gcd(g, abs(v))
                if g == 1:
                    return p2_trim(A), d
    if g > 1:
        A = [[v // g for v in row] for row in A]
        d //= g
    return p2_trim(A), d


def p2_add(A, dA: int, B, dB: int, sB: int = 1):
    g = math.gcd(dA, dB)
    mA = dB // g
    mB = (dA // g) * sB
    dC = (dA // g) * dB
    nu = max(len(A), len(B))
    nw = max(len(A[0]), len(B[0]))
    C = [[0] * nw for _ in range(nu)]
    for i, row in enumerate(A):
        c_row = C[i]
        for j, v in enumerate(row):
            if v:
                c_row[j] += v * mA
    for i, row in enumerate(B):
        c_row = C[i]
        for j, v in enumerate(row):
            if v:
                c_row[j] += v * mB
    return p2_reduce(C, dC)


def p2_mul(A, dA: int, B, dB: int):
    nuA, nwA = len(A), len(A[0])
    nuB, nwB = len(B), len(B[0])
    C = [[0] * (nwA + nwB - 1) for _ in range(nuA + nuB - 1)]
    for i, rowA in enumerate(A):
        for j, vA in enumerate(rowA):
            if vA:
                for p, rowB in enumerate(B):
                    c_row = C[i + p]
                    for q, vB in enumerate(rowB):
                        if vB:
                            c_row[j + q] += vA * vB
    return p2_reduce(C, dA * dB)


def p2_du(A, dA: int):
    if len(A) <= 1:
        return [[0]], 1
    C = [[i * v for v in A[i]] for i in range(1, len(A))]
    return p2_reduce(C, dA)


def p2_dw(A, dA: int):
    if len(A[0]) <= 1:
        return [[0]], 1
    C = [[j * row[j] for j in range(1, len(row))] for row in A]
    return p2_reduce(C, dA)


def p2_div_1_minus_u(A, dA: int):
    """Exact polynomial division of A(u, w) by (1 - u); raises CertRejectError if remainder != 0."""
    nu = len(A) - 1
    nw = len(A[0])
    Q = [[0] * nw for _ in range(max(1, nu))]
    for j in range(nw):
        rem = 0
        for i in range(nu, 0, -1):
            c = A[i][j] - rem
            Q[i - 1][j] = -c
            rem = -c
        if A[0][j] - rem != 0:
            raise CertRejectError(f"Polynomial K(u,w) not divisible by (1-u) at w^{j}: rem={A[0][j] - rem}")
    return p2_reduce(Q, dA)


# =====================================================================
# Exact Integer Bernstein Basis Conversion & Subdivision Checks
# =====================================================================
def power_to_bern_2d(A):
    """Return scaled exact integer Bernstein matrix B[i][j] * C(nu,i)*C(nw,j) -> actual scaled by C(nu,nu) common factor?
    Specifically returns exact integer array B_scaled = L * B where L = lcm(C(nu,i)*C(nw,j)) > 0 (positive scalar)."""
    nu = len(A) - 1
    nw = len(A[0]) - 1
    cu = [math.comb(nu, i) for i in range(nu + 1)]
    cw = [math.comb(nw, j) for j in range(nw + 1)]
    lu = 1
    for v in cu:
        lu = math.lcm(lu, v)
    lw = 1
    for v in cw:
        lw = math.lcm(lw, v)
    # 1D power -> Bernstein along u, then along w, exact integer!
    # b_i = sum_{k=0}^i a_k * C(i, k) / C(n, k)
    # Multiply by lu: lu * b_i = sum_{k=0}^i a_k * C(i, k) * (lu // C(n, k))
    M_u = [[math.comb(i, k) * (lu // cu[k]) for k in range(i + 1)] for i in range(nu + 1)]
    M_w = [[math.comb(j, l) * (lw // cw[l]) for l in range(j + 1)] for j in range(nw + 1)]
    tmp = [[0] * (nw + 1) for _ in range(nu + 1)]
    for i in range(nu + 1):
        mi = M_u[i]
        t_row = tmp[i]
        for k, mk in enumerate(mi):
            if mk:
                a_row = A[k]
                for l in range(nw + 1):
                    if a_row[l]:
                        t_row[l] += mk * a_row[l]
    B = [[0] * (nw + 1) for _ in range(nu + 1)]
    for i in range(nu + 1):
        t_row = tmp[i]
        b_row = B[i]
        for j in range(nw + 1):
            mj = M_w[j]
            s = 0
            for l, ml in enumerate(mj):
                if ml and t_row[l]:
                    s += ml * t_row[l]
            b_row[j] = s
    # Divide out global positive gcd to keep integers compact!
    g = 0
    for row in B:
        for v in row:
            if v:
                g = math.gcd(g, abs(v))
                if g == 1:
                    return B
    if g > 1:
        B = [[v // g for v in row] for row in B]
    return B


def split_1d_exact(vec):
    """Exact de Casteljau midpoint split scaled by 2^n (positive constant, preserves all signs!)."""
    n = len(vec) - 1
    cur = list(vec)
    left = [cur[0] << n]
    right = [cur[n] << n]
    for r in range(1, n + 1):
        cur = [cur[i] + cur[i + 1] for i in range(n - r + 1)]
        sh = n - r
        left.append(cur[0] << sh)
        right.append(cur[-1] << sh)
    right.reverse()
    return left, right


def split_u(B):
    nu = len(B) - 1
    nw = len(B[0])
    L = [[0] * nw for _ in range(nu + 1)]
    R = [[0] * nw for _ in range(nu + 1)]
    for j in range(nw):
        col = [B[i][j] for i in range(nu + 1)]
        cl, cr = split_1d_exact(col)
        for i in range(nu + 1):
            L[i][j] = cl[i]
            R[i][j] = cr[i]
    return L, R


def split_w(B):
    L = []
    R = []
    for row in B:
        rl, rr = split_1d_exact(row)
        L.append(rl)
        R.append(rr)
    return L, R


def bern_positive(B, name: str, max_leaves: int = 8000) -> int:
    stack = [(B, 0)]
    leaves = 0
    while stack:
        A, dep = stack.pop()
        mn = min(min(r) for r in A)
        if mn > 0:
            leaves += 1
            continue
        nu = len(A) - 1
        nw = len(A[0]) - 1
        if A[0][0] <= 0 or A[0][nw] <= 0 or A[nu][0] <= 0 or A[nu][nw] <= 0:
            raise CertRejectError(f"Bernstein positivity failed for {name}: non-positive corner at depth {dep}")
        if leaves + len(stack) > max_leaves:
            raise CertRejectError(f"Bernstein positivity exceeded {max_leaves} leaves for {name}")
        if nu > 0 and (nw == 0 or dep % 2 == 0):
            L, R = split_u(A)
        else:
            L, R = split_w(A)
        stack.append((R, dep + 1))
        stack.append((L, dep + 1))
    return leaves


def bern_separate(B1, B2, max_leaves: int = 4000) -> int:
    """Certify B1 > 0 whenever B2 == 0 on [0,1]^2 (matches [Gu2026] s4.1 Item 2)."""
    stack = [(B1, B2, 0)]
    leaves = 0
    while stack:
        A1, A2, dep = stack.pop()
        mn1 = min(min(r) for r in A1)
        if mn1 > 0:
            leaves += 1
            continue
        mn2 = min(min(r) for r in A2)
        mx2 = max(max(r) for r in A2)
        if mn2 > 0 or mx2 < 0:
            leaves += 1
            continue
        if leaves + len(stack) > max_leaves:
            raise CertRejectError(f"Bernstein separation(B, U) exceeded {max_leaves} leaves")
        if dep % 2 == 0:
            L1, R1 = split_u(A1)
            L2, R2 = split_u(A2)
        else:
            L1, R1 = split_w(A1)
            L2, R2 = split_w(A2)
        stack.append((R1, R2, dep + 1))
        stack.append((L1, L2, dep + 1))
    return leaves


def sign_changes_1d(vec) -> int:
    prev = 0
    changes = 0
    for v in vec:
        if v > 0:
            if prev < 0:
                changes += 1
            prev = 1
        elif v < 0:
            if prev > 0:
                changes += 1
            prev = -1
    return changes


def bern_unique_root_1d(B_col, max_leaves: int = 2000) -> int:
    """Certify 1D polynomial U(u,0) has U(0,0)>0, U(1,0)<0 and EXACTLY ONE simple root in [0,1]."""
    vec0 = [r[0] for r in B_col]
    if vec0[0] <= 0 or vec0[-1] >= 0:
        raise CertRejectError(f"U(u,0) endpoint signs invalid: U(0,0)={vec0[0]}, U(1,0)={vec0[-1]}")
    stack = [(vec0, 0)]
    crossings = 0
    leaves = 0
    while stack:
        v, dep = stack.pop()
        mn, mx = min(v), max(v)
        if mn > 0 or mx < 0:
            leaves += 1
            continue
        if v[0] != 0 and v[-1] != 0 and sign_changes_1d(v) == 1:
            crossings += 1
            leaves += 1
            continue
        if leaves + len(stack) > max_leaves or dep > 60:
            raise CertRejectError(f"U(u,0) unique root isolation failed at depth {dep}")
        L, R = split_1d_exact(v)
        # Note if midpoint is exact 0 (L[-1] == 0), count as root only if isolated; reject degenerate case cleanly
        if L[-1] == 0:
            raise CertRejectError("U(u,0) hit exact dyadic root at subdivision midpoint")
        stack.append((R, dep + 1))
        stack.append((L, dep + 1))
    if crossings != 1:
        raise CertRejectError(f"U(u,0) must have exactly 1 crossing on [0,1], found {crossings}")
    return crossings


# =====================================================================
# Exact Scaled-Integer Machin Pi & Taylor Cosine (Scale S = 2^160)
# =====================================================================
SHIFT = 192
SCALE = 1 << SHIFT


def exact_arctan_inv_bounds(q: int, shift: int):
    """Return (lo, hi) integers with lo / 2^shift < arctan(1/q) < hi / 2^shift."""
    # Alternating Leibniz series: sum_{k>=0} (-1)^k / ((2k+1) * q^{2k+1})
    q2 = q * q
    # Extra guard bits so truncation + per-term floor errors stay <= 2 ULPs
    gshift = shift + 24
    term = (1 << gshift) // q
    s_lo = 0
    s_hi = 0
    k = 0
    while term > 0:
        denom = 2 * k + 1
        # term_exact is in [term, term + 1] (since term = floor(2^gshift / q^{2k+1})? Wait: track exact integer!)
        # Even cleaner: compute exact quotient floor((1 << gshift) // (denom * q^{2k+1}))!
        q_pow = pow(q, denom)
        t_dn = (1 << gshift) // (denom * q_pow)
        t_up = t_dn + 1
        if k % 2 == 0:
            s_lo += t_dn
            s_hi += t_up
        else:
            s_lo -= t_up
            s_hi -= t_dn
        if t_up == 1 and t_dn == 0:
            # Next alternating term is strictly bounded by 1 / 2^gshift!
            if (k + 1) % 2 == 0:
                s_hi += 1
            else:
                s_lo -= 1
            break
        k += 1
        term = t_dn
    return (s_lo >> 24), ((s_hi + (1 << 24) - 1) >> 24)


def exact_pi_bounds(shift: int = SHIFT):
    """Exact Machin formula: pi = 16*arctan(1/5) - 4*arctan(1/239)."""
    a5_lo, a5_hi = exact_arctan_inv_bounds(5, shift + 6)
    a239_lo, a239_hi = exact_arctan_inv_bounds(239, shift + 6)
    pi_lo_g = 16 * a5_lo - 4 * a239_hi
    pi_hi_g = 16 * a5_hi - 4 * a239_lo
    return (pi_lo_g >> 6), ((pi_hi_g + (1 << 6) - 1) >> 6)


def exact_cos_rat_pi(m: int, denom: int, pi_lo: int, pi_hi: int):
    """Return (c_lo, c_hi) integers with c_lo / SCALE <= cos(m * pi / denom) <= c_hi / SCALE."""
    # Exact symmetry reduction mod 2*denom (period 2*pi)
    two_d = 2 * denom
    r = m % two_d
    if r > denom:
        r = two_d - r  # cos(2pi - x) = cos(x) -> r in [0, denom]
    sign = 1
    if 2 * r > denom:
        r = denom - r  # cos(pi - x) = -cos(x) -> r in [0, denom/2], phi in [0, pi/2]
        sign = -1
    if r == 0:
        return (SCALE, SCALE) if sign == 1 else (-SCALE, -SCALE)
    if 2 * r == denom:
        return (0, 0)
    # phi in (0, pi/2): exact bounds phi_lo = floor(r * pi_lo / denom), phi_hi = ceil(r * pi_hi / denom)
    # Use extra 16 guard bits
    g = 16
    gs = SHIFT + g
    phi_lo = ((r * pi_lo) << g) // denom
    phi_hi = (((r * pi_hi) << g) + denom - 1) // denom
    # Since cos is strictly DECREASING on [0, pi/2]:
    #   cos(phi_hi) <= cos(phi) <= cos(phi_lo)!
    # Evaluate alternating Taylor sum_{n=0}^{N} (-1)^n x^{2n} / (2n)! for x = phi_lo (upper) and x = phi_hi (lower).
    def eval_cos_tay(x_g: int):
        x2_dn = (x_g * x_g) >> gs
        x2_up = x2_dn + 1
        t_dn = 1 << gs
        t_up = 1 << gs
        sum_dn = 1 << gs
        sum_up = 1 << gs
        n = 1
        while True:
            fac = (2 * n - 1) * (2 * n)
            t_dn_new = (t_dn * x2_dn) // (fac << gs)
            t_up_new = (t_up * x2_up + (fac << gs) - 1) // (fac << gs)
            if n % 2 == 1:
                sum_dn -= t_up_new
                sum_up -= t_dn_new
            else:
                sum_dn += t_dn_new
                sum_up += t_up_new
            t_dn, t_up = t_dn_new, t_up_new
            if t_up <= 1 and n % 2 == 0:
                # Truncating right after an EVEN n adds +term_even, next odd term is <= t_up, so sum_dn -= t_up!
                sum_dn -= t_up
                break
            n += 1
        return sum_dn, sum_up

    c_lo_g, _ = eval_cos_tay(phi_hi)
    _, c_hi_g = eval_cos_tay(phi_lo)
    c_lo = c_lo_g >> g
    c_hi = (c_hi_g + (1 << g) - 1) >> g
    if sign == 1:
        return c_lo, c_hi
    return -c_hi, -c_lo


def fp_mul(a: int, b: int) -> int:
    """Round-toward-zero fixed-point multiply (a * b) / SCALE (error <= 1 ULP = 1/SCALE)."""
    prod = a * b
    return prod >> SHIFT if prod >= 0 else -((-prod) >> SHIFT)


def verify_certificate(cert: dict) -> dict:
    t0 = time.perf_counter()
    if not isinstance(cert, dict):
        raise CertRejectError("Root JSON must be object")
    req_keys = ("schema_version", "constant_id", "side", "claimed_upper_bound", "parameters", "g_int", "y_int", "q_int", "P_int")
    for k in req_keys:
        if k not in cert:
            raise CertRejectError(f"Missing required key: {k}")
    if cert["constant_id"] != "C_22a" or cert["side"] != "upper_bound":
        raise CertRejectError("Invalid constant_id or side")
    B_claim = parse_exact_rat(cert["claimed_upper_bound"], "claimed_upper_bound")
    if B_claim <= 0:
        raise CertRejectError("claimed_upper_bound must be positive")
    gu_sota = Fraction(8568893, 1000000)
    if B_claim >= gu_sota:
        raise CertRejectError(f"claimed_upper_bound {B_claim} does not beat live SOTA [Gu2026] {gu_sota}")

    par = cert["parameters"]
    if not isinstance(par, dict):
        raise CertRejectError("parameters must be object")
    d = parse_exact_int(par.get("d"), "d", 1, INT64_MAX)
    pow_om = parse_exact_int(par.get("pow_om"), "pow_om", 1, 100)
    degG = parse_exact_int(par.get("degG"), "degG", 1, 64)
    degYu = parse_exact_int(par.get("degYu"), "degYu", 1, 64)
    degYw = parse_exact_int(par.get("degYw"), "degYw", 1, 64)
    degQ = parse_exact_int(par.get("degQ"), "degQ", 0, 64)
    nP = parse_exact_int(par.get("nP"), "nP", 2, 256)
    mP = parse_exact_int(par.get("mP"), "mP", 2, 256)
    Z = parse_exact_int(par.get("Z"), "Z", 1, INT64_MAX)
    Nu = parse_exact_int(par.get("Nu_fejer"), "Nu_fejer", 4, 4096)
    if Nu % 2 != 0:
        raise CertRejectError(f"Nu_fejer must be even, got {Nu}")
    Ns = parse_exact_int(par.get("Ns_fejer"), "Ns_fejer", 4, 4096)

    g_raw = cert["g_int"]
    y_raw = cert["y_int"]
    q_raw = cert["q_int"]
    P_raw = cert["P_int"]
    if not isinstance(g_raw, list) or len(g_raw) != degG + 1:
        raise CertRejectError("g_int length mismatch")
    if not isinstance(q_raw, list) or len(q_raw) != degQ + 1:
        raise CertRejectError("q_int length mismatch")
    if not isinstance(y_raw, list) or len(y_raw) != degYu + 1 or any(not isinstance(r, list) or len(r) != degYw + 1 for r in y_raw):
        raise CertRejectError("y_int shape mismatch")
    if not isinstance(P_raw, list) or len(P_raw) != nP or any(not isinstance(r, list) or len(r) != mP for r in P_raw):
        raise CertRejectError("P_int shape mismatch")

    g_int = [parse_exact_int(v, f"g_int[{i}]") for i, v in enumerate(g_raw)]
    q_int = [parse_exact_int(v, f"q_int[{i}]") for i, v in enumerate(q_raw)]
    y_int = [[parse_exact_int(v, f"y_int[{i}][{j}]") for j, v in enumerate(r)] for i, r in enumerate(y_raw)]
    P_int = [[parse_exact_int(v, f"P_int[{i}][{j}]") for j, v in enumerate(r)] for i, r in enumerate(P_raw)]

    # 1. Exact integer polynomial construction & divisibility check (1-u) | K
    G_p, dG = p2_reduce([[c] for c in cheb_to_power_1d(g_int)], d)
    Q_p, dQ = p2_reduce([[c] for c in cheb_to_power_1d(q_int)], d)
    om_p = [[1]]
    for _ in range(pow_om):
        om_p, _ = p2_mul(om_p, 1, [[1], [-1]], 1)
    omQ_p, d_omQ = p2_mul(om_p, 1, Q_p, dQ)
    lam_p, dlam = p2_add([[1]], 1, omQ_p, d_omQ, sB=-1)
    Y_p, dY = p2_reduce(cheb_to_power_2d(y_int), d)
    p0_p = [[1, 2, 1], [0, 0, 0], [3, -2, -1]]
    h_p = [[0], [0], [1], [0], [-1]]
    hY_p, dhY = p2_mul(h_p, 1, Y_p, dY)
    p_p, dp = p2_add(p0_p, 4, hY_p, dhY)
    pu_p, dpu = p2_du(p_p, dp)
    pw_p, dpw = p2_dw(p_p, dp)
    tpw_p, dtpw = p2_mul([[1, -1]], 2, pw_p, dpw)
    B_p, dB = p2_add(p_p, dp, tpw_p, dtpw, sB=-1)
    lamu_p, dlamu = p2_du(lam_p, dlam)
    u1_p, du1 = p2_mul([[2], [0], [-3]], 1, p_p, dp)
    u2_p, du2 = p2_mul([[0], [1], [0], [-1]], 4, pu_p, dpu)
    u12_p, du12 = p2_add(u1_p, du1, u2_p, du2)
    uA_p, duA = p2_mul(lam_p, dlam, u12_p, du12)
    qp_p, dqp = p2_mul([[0], [1], [0], [-1]], 2, p_p, dp)
    uB_p, duB = p2_mul(qp_p, dqp, lamu_p, dlamu)
    U_p, dU = p2_add(uA_p, duA, uB_p, duB)
    Gu_p, dGu = p2_du(G_p, dG)
    L1_p, dL1 = p2_mul([[1], [0], [-2]], 1, G_p, dG)
    L2_p, dL2 = p2_mul([[0], [1], [0], [-1]], 1, Gu_p, dGu)
    L_p, dL = p2_add(L1_p, dL1, L2_p, dL2)
    Gt_p, dGt = p2_mul(G_p, dG, [[1, -1]], 1)
    X1_p, dX1 = p2_mul(Gt_p, dGt, U_p, dU)
    lamL_p, dlamL = p2_mul(lam_p, dlam, L_p, dL)
    wB_p, dwB = p2_mul([[0, 1]], 1, B_p, dB)
    X2_p, dX2 = p2_mul(lamL_p, dlamL, wB_p, dwB)
    X_p, dX = p2_add(X1_p, dX1, X2_p, dX2)
    G2_p, dG2 = p2_mul(G_p, dG, G_p, dG)
    K1_p, dK1 = p2_mul(G2_p, dG2, p_p, dp)
    X2sq_p, dX2sq = p2_mul(X_p, dX, X_p, dX)
    lamB_p, dlamB = p2_mul(lam_p, dlam, B_p, dB)
    lamB2_p, dlamB2 = p2_mul(lamB_p, dlamB, lamB_p, dlamB)
    K3_p, dK3 = p2_mul([[0, 0], [0, 0], [0, 4], [0, 0], [0, -4]], 1, lamB2_p, dlamB2)
    K12_p, dK12 = p2_add(K1_p, dK1, X2sq_p, dX2sq, sB=-1)
    K_p, dK = p2_add(K12_p, dK12, K3_p, dK3, sB=-1)
    # Crucial smoothness/regularity check at u = 1: (1 - u) MUST divide K(u, w) identically!
    Kdiv_p, dKdiv = p2_div_1_minus_u(K_p, dK)
    E_p, dE = p2_mul([[1], [1]], 1, Kdiv_p, dKdiv)
    W_p, dW = p2_mul([[0], [0], [0], [0], [0], [0], [1], [-1], [-1], [1]], 1, lam_p, dlam)

    # 2. All 6 exact integer Bernstein geometry checks
    lG = bern_positive(power_to_bern_2d(G_p), "G")
    llam = bern_positive(power_to_bern_2d(lam_p), "lam")
    lp = bern_positive(power_to_bern_2d(p_p), "p")
    lE = bern_positive(power_to_bern_2d(E_p), "E")
    lBU = bern_separate(power_to_bern_2d(B_p), power_to_bern_2d(U_p))
    nc = bern_unique_root_1d(power_to_bern_2d([[r[0]] for r in U_p]))
    t_bern = time.perf_counter() - t0

    # 3. Exact degree sufficiency check for Fejer-1 quadrature!
    deg_u_E = len(E_p) - 1
    deg_w_E = len(E_p[0]) - 1
    deg_u_W = len(W_p) - 1
    D_u = deg_u_W + 2 * deg_u_E + 6 * (nP - 1)
    D_s = 2 * (1 + 2 * deg_w_E + 6 * (mP - 1))
    if Nu < D_u + 1:
        raise CertRejectError(f"Nu_fejer={Nu} insufficient for exact u-degree {D_u} (need >= {D_u + 1})")
    if 2 * Ns < D_s + 2:
        raise CertRejectError(f"2*Ns_fejer={2 * Ns} insufficient for exact even s-degree {D_s} (need >= {D_s + 2})")

    # 4. Exact Machin pi and exact Taylor cosine tables for Fejer-1 nodes & weights!
    pi_lo, pi_hi = exact_pi_bounds(SHIFT)
    pi_lo_f = Fraction(pi_lo, SCALE)
    pi_hi_f = Fraction(pi_hi, SCALE)

    # Exact Wallis volume integral: V_tilde = Va * pi + Vb
    Ja = [Fraction(1, 4), Fraction(0)]
    Jb = [Fraction(0), Fraction(1, 3)]
    for k in range(2, len(G_p) + 5):
        fac = Fraction(k - 1, k + 2)
        Ja.append(fac * Ja[k - 2])
        Jb.append(fac * Jb[k - 2])
    Va = sum((G_p[i][0] * Ja[i + 4] for i in range(len(G_p))), Fraction(0)) / dG
    Vb = sum((G_p[i][0] * Jb[i + 4] for i in range(len(G_p))), Fraction(0)) / dG
    V_tilde_hi = (Va * pi_hi_f if Va >= 0 else Va * pi_lo_f) + Vb
    if V_tilde_hi <= 0:
        raise CertRejectError("Non-positive V_tilde_hi")

    # Build cosine tables for u-nodes: theta_i = (2i+1)*pi / (2*Nu), i=0..Nu-1
    # Note symmetry: cos(theta_{Nu-1-i}) = -cos(theta_i), and we also need cos(2*r*theta_i) for Fejer weights!
    # Every angle is m * pi / (2 * Nu) for m in [0, 4*Nu-1]; by symmetry only need m in [0, Nu] (<= 856 cosines)!
    half_Nu = Nu // 2
    cos_u_base = [0] * (Nu + 1)
    max_cos_u_err = 0
    for m in range(Nu + 1):
        cl, ch = exact_cos_rat_pi(m, 2 * Nu, pi_lo, pi_hi)
        mid = (cl + ch) // 2
        err = (ch - cl + 1) // 2
        cos_u_base[m] = mid
        if err > max_cos_u_err:
            max_cos_u_err = err

    def cos_u_idx(m: int) -> int:
        r = m % (4 * Nu)
        if r > 2 * Nu:
            r = 4 * Nu - r
        if r <= Nu:
            return cos_u_base[r]
        return -cos_u_base[2 * Nu - r]

    # Exact s-angles: theta_sj = (2j+1)*pi / (4*Ns), j=0..Ns-1 -> m * pi / (4*Ns), need m in [0, 2*Ns] (<= 736 cosines)!
    cos_s_base = [0] * (2 * Ns + 1)
    max_cos_s_err = 0
    for m in range(2 * Ns + 1):
        cl, ch = exact_cos_rat_pi(m, 4 * Ns, pi_lo, pi_hi)
        mid = (cl + ch) // 2
        err = (ch - cl + 1) // 2
        cos_s_base[m] = mid
        if err > max_cos_s_err:
            max_cos_s_err = err

    def cos_s_idx(m: int) -> int:
        r = m % (8 * Ns)
        if r > 4 * Ns:
            r = 8 * Ns - r
        if r <= 2 * Ns:
            return cos_s_base[r]
        return -cos_s_base[4 * Ns - r]

    eps_cos_u = Fraction(max_cos_u_err, SCALE)
    eps_cos_s = Fraction(max_cos_s_err, SCALE)
    ulp = Fraction(1, SCALE)

    # Nodes & Fejer-1 weights on [0,1] for u (size Nu) and folded [0,1] for s (size Ns)
    # u_i = (1 + cos(theta_i)) / 2, z_u_i = 2*u_i - 1 = cos(theta_i)!
    zu_hat = [cos_u_idx(2 * i + 1) for i in range(Nu)]
    u_hat = [(SCALE + z) >> 1 for z in zu_hat]
    err_zu = eps_cos_u
    err_u = eps_cos_u / 2 + ulp

    # Fejer-1 weights for u: wu_i = (1 / Nu) * (1 - 2 * sum_{r=1}^{(Nu-1)//2} cos(2*r*(2i+1)*pi/(2*Nu)) / (4*r^2 - 1))
    # Note wu_{Nu-1-i} == wu_i (symmetric)!
    rmax_u = (Nu - 1) // 2
    wu_hat = [0] * Nu
    # Exact sum_{r=1}^{rmax_u} 1/(4r^2 - 1) = rmax_u / (2*rmax_u + 1) < 1/2!
    for i in range((Nu + 1) // 2):
        acc = SCALE
        m_step = 2 * (2 * i + 1)
        for r in range(1, rmax_u + 1):
            c_val = cos_u_idx(r * m_step)
            den_r = 4 * r * r - 1
            # Round toward zero: error <= 1 ULP per term
            term = (2 * c_val) // den_r if c_val >= 0 else -((-2 * c_val) // den_r)
            acc -= term
        w_val = acc // Nu
        wu_hat[i] = w_val
        wu_hat[Nu - 1 - i] = w_val
    err_wu = (2 * eps_cos_u * Fraction(rmax_u, 2 * rmax_u + 1) + rmax_u * ulp) / Nu + ulp
    for i in range(Nu):
        if Fraction(wu_hat[i], SCALE) - err_wu <= 0:
            raise CertRejectError(f"Non-positive Fejer-1 u-weight at i={i}")

    # Nodes & folded Fejer-1 weights for s: s_j = cos((2j+1)*pi/(4*Ns)), w_j = s_j^2, z_w_j = 2*w_j - 1 = cos(2*theta_sj)!!
    # WHOA! Notice 2*s_j^2 - 1 = cos(2*theta_sj) = cos((2j+1)*pi/(2*Ns)) — DIRECT COSINE LOOKUP, ZERO SQUARING ERROR!!
    zw_hat = [cos_s_idx(2 * (2 * j + 1)) for j in range(Ns)]
    w_hat = [(SCALE + z) >> 1 for z in zw_hat]
    err_zw = eps_cos_s
    err_w = eps_cos_s / 2 + ulp

    rmax_s = Ns - 1  # since M = 2*Ns, floor((2*Ns - 1)/2) = Ns - 1
    ws_hat = [0] * Ns
    for j in range(Ns):
        acc = SCALE
        m_step = 2 * (2 * j + 1)
        for r in range(1, rmax_s + 1):
            c_val = cos_s_idx(r * m_step)
            den_r = 4 * r * r - 1
            term = (2 * c_val) // den_r if c_val >= 0 else -((-2 * c_val) // den_r)
            acc -= term
        ws_hat[j] = acc // Ns
    err_ws = (2 * eps_cos_s * Fraction(rmax_s, 2 * rmax_s + 1) + rmax_s * ulp) / Ns + ulp
    for j in range(Ns):
        if Fraction(ws_hat[j], SCALE) - err_ws <= 0:
            raise CertRejectError(f"Non-positive Fejer-1 s-weight at j={j}")

    # 5. Exact Chebyshev basis tables at u_hat (only half_Nu by symmetry!) and w_hat (Ns)
    # T_k(z_u_i) = cos(k * theta_i) EXACTLY!! AND T_k(z_w_j) = cos(2*k*theta_sj) EXACTLY!!
    # ZERO recurrence drift — EVERY T_k entry is a direct O(1) lookup with error <= eps_cos!!
    max_ku = max(degG, degYu, degQ, nP - 1)
    max_kw = max(degYw, mP - 1)

    # For u_i (i = 0..half_Nu-1): T_k(z_u_i) = cos(k * (2i+1) * pi / (2*Nu))
    Tu_half = [[cos_u_idx(k * (2 * i + 1)) for k in range(max_ku + 1)] for i in range(half_Nu)]
    # Derivatives T'_k(u) = 2 * T'_k(z) via exact recurrence:
    # T'_0(u) = 0, T'_1(u) = 2, T'_{k+1}(u) = 4*T_k(z) + 2*z*T'_k(u) - T'_{k-1}(u) (only up to deg <= 17!)
    max_dku = max(degG, degYu, degQ)
    Tpu_full = [[0] * (max_dku + 1) for _ in range(Nu)]
    for i in range(Nu):
        z = zu_hat[i]
        row = Tpu_full[i]
        row[0] = 0
        if max_dku >= 1:
            row[1] = 2 * SCALE
        for k in range(1, max_dku):
            tk = cos_u_idx(k * (2 * i + 1))
            row[k + 1] = 4 * tk + 2 * fp_mul(z, row[k]) - row[k - 1]

    # Exact error bound on Tpu_full[i][k] via recurrence:
    # e'_0 = 0, e'_1 = 0, e'_{k+1} <= 4*eps_cos_u + 2*(err_zu * (2*k^2) + e'_k + ulp) + e'_{k-1}
    err_Tpu = [Fraction(0)] * (max_dku + 1)
    for k in range(1, max_dku):
        err_Tpu[k + 1] = 4 * eps_cos_u + 2 * (err_zu * (2 * k * k) + err_Tpu[k] + ulp) + err_Tpu[k - 1]

    # For w_j (j = 0..Ns-1): T_k(z_w_j) = cos(2 * k * (2j+1) * pi / (4*Ns))
    Tw_full = [[cos_s_idx(2 * k * (2 * j + 1)) for k in range(max_kw + 1)] for j in range(Ns)]
    Tpw_full = [[0] * (degYw + 1) for _ in range(Ns)]
    for j in range(Ns):
        z = zw_hat[j]
        row = Tpw_full[j]
        row[0] = 0
        if degYw >= 1:
            row[1] = 2 * SCALE
        for k in range(1, degYw):
            tk = cos_s_idx(2 * k * (2 * j + 1))
            row[k + 1] = 4 * tk + 2 * fp_mul(z, row[k]) - row[k - 1]
    err_Tpw = [Fraction(0)] * (degYw + 1)
    for k in range(1, degYw):
        err_Tpw[k + 1] = 4 * eps_cos_s + 2 * (err_zw * (2 * k * k) + err_Tpw[k] + ulp) + err_Tpw[k - 1]

    # 6. Evaluate P_hat[i][j] using even/odd u-symmetry + CPython sum(map(mul, ...))!
    # P(u_i, w_j) = (1/Z) * sum_{a=0}^{nP-1} sum_{b=0}^{mP-1} P_int[a][b] * T_a(z_u_i) * T_b(z_w_j)
    # First M_even[i][b] = sum_{a even} P_int[a][b] * T_a(z_u_i), M_odd[i][b] = sum_{a odd} P_int[a][b] * T_a(z_u_i)
    _mul = operator.mul
    P_even_T = [[P_int[a][b] for a in range(0, nP, 2)] for b in range(mP)]
    P_odd_T = [[P_int[a][b] for a in range(1, nP, 2)] for b in range(mP)]
    Tu_even = [[Tu_half[i][a] for a in range(0, nP, 2)] for i in range(half_Nu)]
    Tu_odd = [[Tu_half[i][a] for a in range(1, nP, 2)] for i in range(half_Nu)]

    # M_uP[i][b] scaled by SCALE (after dividing by Z!)
    M_uP = [None] * Nu
    for i in range(half_Nu):
        te = Tu_even[i]
        to = Tu_odd[i]
        row_hi = [0] * mP
        row_lo = [0] * mP
        for b in range(mP):
            se = sum(map(_mul, te, P_even_T[b]))
            so = sum(map(_mul, to, P_odd_T[b]))
            vp = se + so
            vm = se - so
            row_hi[b] = vp // Z if vp >= 0 else -((-vp) // Z)
            row_lo[b] = vm // Z if vm >= 0 else -((-vm) // Z)
        M_uP[i] = row_hi
        M_uP[Nu - 1 - i] = row_lo

    Tw_P = [row[:mP] for row in Tw_full]

    # 7. Precompute 1D arrays G, Gu, lam, lamu, W at u_hat[0..Nu-1] (scaled by SCALE)!
    G_arr = [0] * Nu
    Gu_arr = [0] * Nu
    lam_arr = [0] * Nu
    lamu_arr = [0] * Nu
    W_arr = [0] * Nu
    Y_u_arr = [None] * Nu
    Yu_u_arr = [None] * Nu
    Yw_u_arr = [None] * Nu
    for i in range(Nu):
        # Full Tu row for i
        if i < half_Nu:
            tu = Tu_half[i]
        else:
            src = Tu_half[Nu - 1 - i]
            tu = [src[k] if (k % 2 == 0) else -src[k] for k in range(max_dku + 1)]
        tpu = Tpu_full[i]
        g_sum = sum(g_int[k] * tu[k] for k in range(degG + 1))
        gu_sum = sum(g_int[k] * tpu[k] for k in range(degG + 1))
        G_arr[i] = g_sum // d if g_sum >= 0 else -((-g_sum) // d)
        Gu_arr[i] = gu_sum // d if gu_sum >= 0 else -((-gu_sum) // d)
        q_sum = sum(q_int[k] * tu[k] for k in range(degQ + 1))
        qu_sum = sum(q_int[k] * tpu[k] for k in range(degQ + 1))
        Qv = q_sum // d if q_sum >= 0 else -((-q_sum) // d)
        Quv = qu_sum // d if qu_sum >= 0 else -((-qu_sum) // d)
        u_v = u_hat[i]
        om = SCALE - u_v
        om_m1 = SCALE
        for _ in range(pow_om - 1):
            om_m1 = fp_mul(om_m1, om)
        om_p = fp_mul(om_m1, om)
        lam_v = SCALE - fp_mul(om_p, Qv)
        lamu_v = pow_om * fp_mul(om_m1, Qv) - fp_mul(om_p, Quv)
        lam_arr[i] = lam_v
        lamu_arr[i] = lamu_v
        # W(u) = u^6 * (1-u)^2 * (1+u) * lam(u)
        u2 = fp_mul(u_v, u_v)
        u6 = fp_mul(fp_mul(u2, u2), u2)
        om2 = fp_mul(om, om)
        W_arr[i] = fp_mul(fp_mul(fp_mul(u6, om2), SCALE + u_v), lam_v)
        # Pre-contract Y(u_i, .) along u: length degYw+1
        yr = [0] * (degYw + 1)
        yur = [0] * (degYw + 1)
        for jw in range(degYw + 1):
            sy = sum(y_int[ku][jw] * tu[ku] for ku in range(degYu + 1))
            syu = sum(y_int[ku][jw] * tpu[ku] for ku in range(degYu + 1))
            yr[jw] = sy // d if sy >= 0 else -((-sy) // d)
            yur[jw] = syu // d if syu >= 0 else -((-syu) // d)
        Y_u_arr[i] = yr
        Yu_u_arr[i] = yur

    Tw_Y = [row[: degYw + 1] for row in Tw_full]
    # Precompute weighted s-factors: ws_1mw[j] = fp_mul(ws_hat[j], SCALE - w_hat[j])
    ws_1mw = [fp_mul(ws_hat[j], SCALE - w_hat[j]) for j in range(Ns)]
    omw_arr = [SCALE - w_hat[j] for j in range(Ns)]
    opw_arr = [SCALE + w_hat[j] for j in range(Ns)]
    opw2_q4 = [fp_mul(opw_arr[j], opw_arr[j]) >> 2 for j in range(Ns)]
    opw_h2 = [opw_arr[j] >> 1 for j in range(Ns)]

    # 8. Main Fejer-1 double quadrature sum (scaled by SCALE) + exact gridwise max(|E_hat|, |P_hat|, |W_hat|)
    I_acc = 0
    max_E_hat = 0
    max_P_hat = 0
    max_W_hat = max(abs(v) for v in W_arr)
    for i in range(Nu):
        u_v = u_hat[i]
        om = SCALE - u_v
        opu = SCALE + u_v
        r_v = fp_mul(u_v, u_v)
        omr = SCALE - r_v
        h_v = fp_mul(r_v, omr)
        q_v = fp_mul(u_v, omr)
        two_u = u_v << 1
        u2_4u3 = two_u - (fp_mul(r_v, u_v) << 2)
        Gv = G_arr[i]
        G2v = fp_mul(Gv, Gv)
        Guv = Gu_arr[i]
        lamv = lam_arr[i]
        lamuv = lamu_arr[i]
        Lv = fp_mul(SCALE - (r_v << 1), Gv) + fp_mul(q_v, Guv)
        lamL = fp_mul(lamv, Lv)
        c_p_U = fp_mul(lamv, (2 * SCALE - 3 * r_v)) + (fp_mul(q_v, lamuv) >> 1)
        c_pu_U = fp_mul(lamv, q_v) >> 2
        m_row = M_uP[i]
        y_row = Y_u_arr[i]
        yu_row = Yu_u_arr[i]
        wu_W = fp_mul(wu_hat[i], W_arr[i])
        row_acc = 0
        for j in range(Ns):
            # P_hat[i][j] = sum_b M_uP[i][b] * Tw_P[j][b] / SCALE
            p_raw = sum(map(_mul, m_row, Tw_P[j]))
            Pv = p_raw >> SHIFT if p_raw >= 0 else -((-p_raw) >> SHIFT)
            apv = abs(Pv)
            if apv > max_P_hat:
                max_P_hat = apv
            # Y, Yu, Yw at (i, j)
            twy = Tw_Y[j]
            tpwy = Tpw_full[j]
            Yv = sum(map(_mul, y_row, twy))
            Yv = Yv >> SHIFT if Yv >= 0 else -((-Yv) >> SHIFT)
            Yuv = sum(map(_mul, yu_row, twy))
            Yuv = Yuv >> SHIFT if Yuv >= 0 else -((-Yuv) >> SHIFT)
            Ywv = sum(map(_mul, y_row, tpwy))
            Ywv = Ywv >> SHIFT if Ywv >= 0 else -((-Ywv) >> SHIFT)

            wv = w_hat[j]
            tv = omw_arr[j]
            pv = fp_mul(omr, opw2_q4[j]) + r_v + fp_mul(h_v, Yv)
            puv = fp_mul(two_u, SCALE - opw2_q4[j]) + fp_mul(u2_4u3, Yv) + fp_mul(h_v, Yuv)
            pwv = fp_mul(omr, opw_h2[j]) + fp_mul(h_v, Ywv)
            Bv = pv - (fp_mul(tv, pwv) >> 1)
            Uv = fp_mul(c_p_U, pv) + fp_mul(c_pu_U, puv)
            Xv = fp_mul(fp_mul(Gv, tv), Uv) + fp_mul(fp_mul(lamL, wv), Bv)
            lamB = fp_mul(lamv, Bv)
            K3v = fp_mul(fp_mul(h_v << 2, wv), fp_mul(lamB, lamB))
            Kv = fp_mul(G2v, pv) - fp_mul(Xv, Xv) - K3v
            # E = (1 + u) * K / (1 - u)
            num_E = Kv * opu
            Ev = num_E // om if num_E >= 0 else -((-num_E) // om)
            aev = abs(Ev)
            if aev > max_E_hat:
                max_E_hat = aev

            P2 = fp_mul(Pv, Pv)
            EP2 = fp_mul(Ev, P2)
            EP3 = fp_mul(EP2, Pv)
            fv = 3 * EP2 - fp_mul(EP3, EP3)
            row_acc += fp_mul(ws_1mw[j], fv)
        I_acc += fp_mul(wu_W, row_acc)

    # 9. RIGOROUS EXACT RATIONAL WORST-CASE QUADRATURE PERTURBATION BOUND!
    # Every bound M_X >= max_{[0,1]^2} |X| and e_X >= max_{i,j} |X_hat[i,j]/S - X(u_i, w_j)| is exact Fraction!
    def b_mul(mA, eA, mB, eB):
        """Exact upper bound on |fp_mul(A_hat, B_hat)/S - A*B| <= mA*eB + mB*eA + eA*eB + ulp."""
        return mA * mB, mA * eB + mB * eA + eA * eB + ulp

    M_G = Fraction(sum(abs(v) for v in g_int), d)
    e_G = M_G * eps_cos_u + ulp
    M_Gu = Fraction(sum(abs(v) * 2 * k * k for k, v in enumerate(g_int)), d)
    e_Gu = sum((Fraction(abs(v), d) * err_Tpu[k] for k, v in enumerate(g_int)), Fraction(0)) + ulp

    M_Q = Fraction(sum(abs(v) for v in q_int), d)
    e_Q = M_Q * eps_cos_u + ulp
    M_Qu = Fraction(sum(abs(v) * 2 * k * k for k, v in enumerate(q_int)), d)
    e_Qu = sum((Fraction(abs(v), d) * err_Tpu[k] for k, v in enumerate(q_int)), Fraction(0)) + ulp

    # om = 1 - u in [0, 1], err_om = err_u; om^{pow_om - 1} via pow_om - 1 fp_muls
    M_om_m1, e_om_m1 = Fraction(1), Fraction(0)
    for _ in range(pow_om - 1):
        M_om_m1, e_om_m1 = b_mul(M_om_m1, e_om_m1, Fraction(1), err_u)
    M_om_p, e_om_p = b_mul(M_om_m1, e_om_m1, Fraction(1), err_u)

    M_omQ, e_omQ = b_mul(M_om_p, e_om_p, M_Q, e_Q)
    M_lam = Fraction(1) + M_omQ
    e_lam = e_omQ

    M_t1, e_t1 = b_mul(M_om_m1, e_om_m1, M_Q, e_Q)
    M_t2, e_t2 = b_mul(M_om_p, e_om_p, M_Qu, e_Qu)
    M_lamu = pow_om * M_t1 + M_t2
    e_lamu = pow_om * e_t1 + e_t2

    # W = u^6 * (1-u)^2 * (1+u) * lam
    M_u2, e_u2 = b_mul(Fraction(1), err_u, Fraction(1), err_u)
    M_u4, e_u4 = b_mul(M_u2, e_u2, M_u2, e_u2)
    M_u6, e_u6 = b_mul(M_u4, e_u4, M_u2, e_u2)
    M_om2, e_om2 = b_mul(Fraction(1), err_u, Fraction(1), err_u)
    M_u6o2, e_u6o2 = b_mul(M_u6, e_u6, M_om2, e_om2)
    M_u6o2p, e_u6o2p = b_mul(M_u6o2, e_u6o2, Fraction(2), err_u)
    M_W, e_W = b_mul(M_u6o2p, e_u6o2p, M_lam, e_lam)

    # Y, Yu, Yw
    M_Y_row = [Fraction(sum(abs(y_int[ku][jw]) for ku in range(degYu + 1)), d) for jw in range(degYw + 1)]
    e_Y_row = [m * eps_cos_u + ulp for m in M_Y_row]
    M_Y = sum(M_Y_row, Fraction(0))
    e_Y = sum((M_Y_row[jw] * eps_cos_s + e_Y_row[jw] * (Fraction(1) + eps_cos_s) for jw in range(degYw + 1)), Fraction(0)) + ulp

    M_Yu_row = [Fraction(sum(abs(y_int[ku][jw]) * 2 * ku * ku for ku in range(degYu + 1)), d) for jw in range(degYw + 1)]
    e_Yu_row = [sum((Fraction(abs(y_int[ku][jw]), d) * err_Tpu[ku] for ku in range(degYu + 1)), Fraction(0)) + ulp for jw in range(degYw + 1)]
    M_Yu = sum(M_Yu_row, Fraction(0))
    e_Yu = sum((M_Yu_row[jw] * eps_cos_s + e_Yu_row[jw] * (Fraction(1) + eps_cos_s) for jw in range(degYw + 1)), Fraction(0)) + ulp

    M_Yw = sum((M_Y_row[jw] * 2 * jw * jw for jw in range(degYw + 1)), Fraction(0))
    e_Yw = sum((M_Y_row[jw] * err_Tpw[jw] + e_Y_row[jw] * (2 * jw * jw + err_Tpw[jw]) for jw in range(degYw + 1)), Fraction(0)) + ulp

    # r, h, q, opw2_q4, opw_h2
    M_r, e_r = M_u2, e_u2
    M_h, e_h = b_mul(M_r, e_r, Fraction(1), e_r)
    M_qv, e_qv = b_mul(Fraction(1), err_u, Fraction(1), e_r)
    M_opw2, e_opw2 = b_mul(Fraction(2), err_w, Fraction(2), err_w)
    M_opw2_4, e_opw2_4 = M_opw2 / 4, e_opw2 / 4 + ulp
    M_opw_2, e_opw_2 = Fraction(1), err_w / 2 + ulp

    M_p1, e_p1 = b_mul(Fraction(1), e_r, M_opw2_4, e_opw2_4)
    M_p2, e_p2 = b_mul(M_h, e_h, M_Y, e_Y)
    M_p = M_p1 + Fraction(1) + M_p2
    e_p = e_p1 + e_r + e_p2

    M_u3, e_u3 = b_mul(M_r, e_r, Fraction(1), err_u)
    M_u24u3, e_u24u3 = Fraction(2) + 4 * M_u3, 2 * err_u + 4 * e_u3
    M_pu1, e_pu1 = b_mul(Fraction(2), 2 * err_u, Fraction(1) + M_opw2_4, e_opw2_4)
    M_pu2, e_pu2 = b_mul(M_u24u3, e_u24u3, M_Y, e_Y)
    M_pu3, e_pu3 = b_mul(M_h, e_h, M_Yu, e_Yu)
    M_pu = M_pu1 + M_pu2 + M_pu3
    e_pu = e_pu1 + e_pu2 + e_pu3

    M_pw1, e_pw1 = b_mul(Fraction(1), e_r, M_opw_2, e_opw_2)
    M_pw2, e_pw2 = b_mul(M_h, e_h, M_Yw, e_Yw)
    M_pw = M_pw1 + M_pw2
    e_pw = e_pw1 + e_pw2

    M_tpw, e_tpw = b_mul(Fraction(1), err_w, M_pw, e_pw)
    M_B = M_p + M_tpw / 2
    e_B = e_p + e_tpw / 2 + ulp

    M_cp1, e_cp1 = b_mul(M_lam, e_lam, Fraction(5), 3 * e_r)
    M_cp2, e_cp2 = b_mul(M_qv, e_qv, M_lamu, e_lamu)
    M_cpU = M_cp1 + M_cp2 / 2
    e_cpU = e_cp1 + e_cp2 / 2 + ulp
    M_cpuU_raw, e_cpuU_raw = b_mul(M_lam, e_lam, M_qv, e_qv)
    M_cpuU, e_cpuU = M_cpuU_raw / 4, e_cpuU_raw / 4 + ulp
    M_U1, e_U1 = b_mul(M_cpU, e_cpU, M_p, e_p)
    M_U2, e_U2 = b_mul(M_cpuU, e_cpuU, M_pu, e_pu)
    M_U, e_U = M_U1 + M_U2, e_U1 + e_U2

    M_L1, e_L1 = b_mul(Fraction(3), 2 * e_r, M_G, e_G)
    M_L2, e_L2 = b_mul(M_qv, e_qv, M_Gu, e_Gu)
    M_L, e_L = M_L1 + M_L2, e_L1 + e_L2
    M_lamL, e_lamL = b_mul(M_lam, e_lam, M_L, e_L)

    M_Gt, e_Gt = b_mul(M_G, e_G, Fraction(1), err_w)
    M_X1, e_X1 = b_mul(M_Gt, e_Gt, M_U, e_U)
    M_lLw, e_lLw = b_mul(M_lamL, e_lamL, Fraction(1), err_w)
    M_X2, e_X2 = b_mul(M_lLw, e_lLw, M_B, e_B)
    M_X, e_X = M_X1 + M_X2, e_X1 + e_X2

    M_G2, e_G2 = b_mul(M_G, e_G, M_G, e_G)
    M_K1, e_K1 = b_mul(M_G2, e_G2, M_p, e_p)
    M_K2, e_K2 = b_mul(M_X, e_X, M_X, e_X)
    M_lB, e_lB = b_mul(M_lam, e_lam, M_B, e_B)
    M_lB2, e_lB2 = b_mul(M_lB, e_lB, M_lB, e_lB)
    M_4hw, e_4hw = b_mul(4 * M_h, 4 * e_h, Fraction(1), err_w)
    M_K3, e_K3 = b_mul(M_4hw, e_4hw, M_lB2, e_lB2)
    M_K, e_K = M_K1 + M_K2 + M_K3, e_K1 + e_K2 + e_K3

    # Division E = (1 + u) * K / (1 - u): lower bound on min_i (1 - u_i)
    min_om = min(Fraction(SCALE - u_hat[i], SCALE) - err_u for i in range(Nu))
    if min_om <= 0:
        raise CertRejectError("Node u_i too close to 1")
    # |(1+u_hat)*K_hat/(1-u_hat) - (1+u)*K/(1-u)| <= [ (2*e_K + M_K*err_u)*om + 2*M_K*err_u ] / (om * (om - err_u)) + ulp
    om_safe = min_om - err_u
    if om_safe <= 0:
        raise CertRejectError("min_om <= err_u")
    M_E = 2 * M_K / min_om
    e_E = (2 * e_K + M_K * err_u + e_K * err_u) / om_safe + (2 * M_K * err_u) / (min_om * om_safe) + ulp

    # P(u, w): exact Chebyshev L1 error propagation
    M_P_col = [Fraction(sum(abs(P_int[a][b]) for a in range(nP)), Z) for b in range(mP)]
    e_P_col = [m * eps_cos_u + ulp for m in M_P_col]
    M_P = sum(M_P_col, Fraction(0))
    e_P = sum((M_P_col[b] * eps_cos_s + e_P_col[b] * (Fraction(1) + eps_cos_s) for b in range(mP)), Fraction(0)) + ulp

    # Tighten M_E, M_P, M_W rigorously via triangle inequality: |X(u_i, w_j)| <= max_{i,j}|X_hat|/S + e_X!
    H_E = Fraction(max_E_hat, SCALE) + e_E
    H_P = Fraction(max_P_hat, SCALE) + e_P
    H_W = Fraction(max_W_hat, SCALE) + e_W

    M_P2, e_P2 = b_mul(H_P, e_P, H_P, e_P)
    M_EP2, e_EP2 = b_mul(H_E, e_E, M_P2, e_P2)
    M_EP3, e_EP3 = b_mul(M_EP2, e_EP2, H_P, e_P)
    M_EP6, e_EP6 = b_mul(M_EP3, e_EP3, M_EP3, e_EP3)
    M_F = 3 * M_EP2 + M_EP6
    e_F = 3 * e_EP2 + e_EP6

    # Quadrature sum error: sum_i wu_i W_i sum_j ws_j (1-w_j) F_{ij}
    sum_wu_hat = Fraction(sum(wu_hat), SCALE)
    sum_ws_hat = Fraction(sum(ws_hat), SCALE)
    e_ws_1mw_tot = Ns * (err_ws + err_ws * err_w + ulp) + sum_ws_hat * err_w
    M_row = sum_ws_hat * M_F + e_ws_1mw_tot * M_F
    e_row = sum_ws_hat * e_F + e_ws_1mw_tot * (M_F + e_F) + Ns * ulp

    e_wuW_tot = sum_wu_hat * e_W + Nu * (err_wu * (H_W + e_W) + ulp)
    M_wuW_tot = sum_wu_hat * H_W
    err_I_total = M_wuW_tot * e_row + e_wuW_tot * (M_row + e_row) + Nu * ulp

    I_mid = Fraction(I_acc, SCALE)
    I_lb = I_mid - err_I_total
    if I_lb <= 0:
        im_10 = (I_mid.numerator * (10 ** 10)) // I_mid.denominator
        eb = err_I_total.numerator.bit_length() - err_I_total.denominator.bit_length()
        raise CertRejectError(f"Certified helicity lower bound I_lb <= 0 (I_mid_e10={im_10}, err_log2={eb})")

    # 10. Exact rational world-record inequality: 96 * pi_hi * V_tilde_hi^4 < B_claim^4 * I_lb^3!
    lhs = 96 * pi_hi_f * (V_tilde_hi ** 4)
    rhs = (B_claim ** 4) * (I_lb ** 3)
    if not (lhs < rhs):
        raise CertRejectError(f"Claimed upper bound {B_claim} NOT certified: lhs >= rhs")

    # Compute exact 10-digit decimal string of certified upper bound (lhs / I_lb^3)^{1/4} using pure integer isqrt!
    # r4_hi = ceil((lhs / I_lb^3) * 10^40) / 10^40 -> two exact integer ceiling square roots -> 10 exact decimal digits!
    r4_frac = lhs / (I_lb ** 3)
    ten40 = 10 ** 40
    r4_scaled = (r4_frac.numerator * ten40 + r4_frac.denominator - 1) // r4_frac.denominator
    r2_scaled = math.isqrt(r4_scaled - 1) + 1
    r1_scaled = math.isqrt(r2_scaled - 1) + 1
    int_part, frac_part = divmod(r1_scaled, 10 ** 10)
    rat_str = f"{int_part}.{frac_part:010d}"

    return {
        "claimed_upper_bound": str(B_claim),
        "certified_ratio_ub_10dp": rat_str,
        "bernstein_leaves": {"G": lG, "lam": llam, "p": lp, "E": lE, "sep_BU": lBU, "cross_U0": nc},
        "degrees": {"D_u": D_u, "D_s": D_s, "Nu": Nu, "Ns": Ns},
        "err_I_bits": -(err_I_total.numerator.bit_length() - err_I_total.denominator.bit_length()),
        "bern_ms": int(t_bern * 1000),
        "total_ms": int((time.perf_counter() - t0) * 1000),
    }


def run_negative_controls(raw_text: str, cert: dict):
    """13 adversarial negative controls — EVERY SINGLE ONE must raise CertRejectError!"""
    results = []

    def expect_reject_str(name: str, bad_raw: str):
        try:
            obj = load_strict_json(bad_raw)
            verify_certificate(obj)
        except CertRejectError as ex:
            results.append((name, True, str(ex)))
            return
        raise RuntimeError(f"NEGATIVE CONTROL FAILED TO REJECT: {name}")

    def expect_reject_obj(name: str, bad_obj, must_contain: str = ""):
        try:
            verify_certificate(bad_obj)
        except CertRejectError as ex:
            if must_contain and must_contain not in str(ex):
                raise RuntimeError(f"NEGATIVE CONTROL {name} rejected for unexpected reason: {ex}")
            results.append((name, True, str(ex)))
            return
        raise RuntimeError(f"NEGATIVE CONTROL FAILED TO REJECT: {name}")

    # NC1: Duplicate key at root
    expect_reject_str("NC1_dup_key_root", '{"constant_id":"C_22a","constant_id":"C_22a"}')
    # NC2: Duplicate key nested inside parameters
    expect_reject_str("NC2_dup_key_nested", '{"parameters":{"d":1000000000,"d":1000000000}}')
    # NC3: JSON float literal
    expect_reject_str("NC3_json_float", '{"claimed_upper_bound":8.568889}')
    # NC4: JSON scientific float
    expect_reject_str("NC4_json_sci_float", '{"parameters":{"d":1E9}}')
    # NC5: JSON NaN constant
    expect_reject_str("NC5_json_nan", '{"parameters":{"d":NaN}}')

    # NC6: 2^63 integer wraparound / overflow in g_int[0]
    c6 = copy.deepcopy(cert)
    c6["g_int"][0] = 1 << 63
    expect_reject_obj("NC6_int64_overflow", c6)

    # NC7: Forged tighter claimed_upper_bound (8568888/1000000)
    c7 = copy.deepcopy(cert)
    c7["claimed_upper_bound"] = "8568888/1000000"
    expect_reject_obj("NC7_forged_ub", c7)

    # NC8: Broken G positivity (negate g_int)
    c8 = copy.deepcopy(cert)
    c8["g_int"] = [-v for v in c8["g_int"]]
    expect_reject_obj("NC8_broken_G_pos", c8)

    # NC9: Broken E positivity (large perturbation to y_int[0][0])
    c9 = copy.deepcopy(cert)
    c9["y_int"][0][0] += 500000000
    expect_reject_obj("NC9_broken_E_pos", c9)

    # NC10: Broken (1-u)|K divisibility (corrupt pow_om -> 1 breaks K(1,w)=0? Wait: K(1,w)=0 only if lam(1)=1 & lam'(1)=0 -> pow_om=1 gives lam'(1)!=0!)
    # Check: if pow_om = 1, lam(1)=1, lam'(1)=-Q(1)!=0, wait: at u=1, q(1)=0 so U(1,w)=-lam(1)=-1 still, K(1,w)=0!
    # Instead corrupt q_int so lam dips negative!
    c10 = copy.deepcopy(cert)
    c10["q_int"][0] = 100000000000
    expect_reject_obj("NC10_broken_lam_pos", c10)

    # NC11: Insufficient Fejer-1 quadrature nodes (even Nu_fejer = 854 < 856)
    c11 = copy.deepcopy(cert)
    c11["parameters"]["Nu_fejer"] = 854
    expect_reject_obj("NC11_insufficient_Nu", c11, "insufficient")

    # NC12: Corrupted P_int (all zeros -> I_lb <= 0)
    c12 = copy.deepcopy(cert)
    c12["P_int"] = [[0] * len(r) for r in c12["P_int"]]
    expect_reject_obj("NC12_zero_P_int", c12)

    # NC13: Odd Fejer-1 u-node count (Nu_fejer = 857, must be even for half_Nu symmetry)
    c13 = copy.deepcopy(cert)
    c13["parameters"]["Nu_fejer"] = 857
    expect_reject_obj("NC13_odd_Nu", c13, "even")

    return results


def main():
    base_dir = Path(__file__).resolve().parent
    args = [a for a in sys.argv[1:] if a != "--no-nc"]
    run_nc = "--no-nc" not in sys.argv[1:]
    cert_path = Path(args[0]).resolve() if args else (base_dir / "c22a_ub_cert.json")
    raw_text = cert_path.read_text(encoding="utf-8")
    cert = load_strict_json(raw_text)
    res = verify_certificate(cert)
    print("C_22a UB ENGINE-1 PASS:", json.dumps(res, sort_keys=True))
    if run_nc:
        ncs = run_negative_controls(raw_text, cert)
        print(f"C_22a UB ENGINE-1 NCs REJECTED: {len(ncs)}/{len(ncs)}")
        for name, ok, msg in ncs:
            print(f"  [PASS-REJECT] {name}: {msg[:90]}")


if __name__ == "__main__":
    try:
        main()
    except CertRejectError as exc:
        print(f"REJECTED: {exc}", file=sys.stderr)
        sys.exit(1)
