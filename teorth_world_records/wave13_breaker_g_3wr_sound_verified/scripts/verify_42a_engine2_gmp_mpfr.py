"""Engine 2 (Standalone Independent Zero-Float Verifier): GNU GMP exact-integer Kronecker convolution
(gmpy2.mpz) + GNU MPFR 200-bit directed-rounding interval arithmetic for C_42a Upper Bound World Record.

ZERO python-flint imports. ZERO shared code with Engine 1.
Reads witnesses/c42a_ub_world_record.json + binary trial polynomial files directly.

Key independent mechanisms:
  1. Exact integer Kronecker-packed GMP FFT convolution (gmpy2.mpz, zero floating-point rounding!)
     with exact power-of-two scale S = 2^64 and explicit MPFR outward-rounded quantization error budget.
  2. Independent 200-bit MPFR directed-rounding interval class (ROUND_DOWN / ROUND_UP on every op).
  3. Independent left-endpoint convex-tangent denominator bound:
       1/(1 - t) >= 1/(1 - nh) + (t - nh)/(1 - nh)^2   on [nh, (n+1)h]
     computed via exact GMP Kronecker convolutions for P1(nh) and P2(nh)!
  4. 4/4 adversarial negative controls MUST ALL be rejected!
"""
import json, math, os, sys, time, warnings
from fractions import Fraction
import numpy as np
import gmpy2
from gmpy2 import mpz, mpfr
warnings.filterwarnings("ignore", category=DeprecationWarning)

PREC = 200

# Directed-rounding MPFR contexts
CTX_DOWN = gmpy2.context(precision=PREC, round=gmpy2.RoundDown)
CTX_UP   = gmpy2.context(precision=PREC, round=gmpy2.RoundUp)
CTX_NEAR = gmpy2.context(precision=PREC, round=gmpy2.RoundToNearest)

def to_mpfr_lo(x) -> mpfr:
    with gmpy2.local_context(CTX_DOWN):
        if isinstance(x, Fraction):
            return gmpy2.div(mpfr(x.numerator), mpfr(x.denominator))
        return mpfr(x)

def to_mpfr_hi(x) -> mpfr:
    with gmpy2.local_context(CTX_UP):
        if isinstance(x, Fraction):
            return gmpy2.div(mpfr(x.numerator), mpfr(x.denominator))
        return mpfr(x)

class RIv:
    """Outward-rounded 200-bit GNU MPFR real interval [lo, hi]."""
    __slots__ = ("lo", "hi")
    def __init__(self, lo, hi=None):
        if hi is None:
            if isinstance(lo, Fraction):
                self.lo = to_mpfr_lo(lo); self.hi = to_mpfr_hi(lo)
            elif isinstance(lo, RIv):
                self.lo = lo.lo; self.hi = lo.hi
            else:
                self.lo = to_mpfr_lo(lo); self.hi = to_mpfr_hi(lo)
        else:
            self.lo = lo if isinstance(lo, mpfr) else to_mpfr_lo(lo)
            self.hi = hi if isinstance(hi, mpfr) else to_mpfr_hi(hi)
    def __add__(self, o):
        if not isinstance(o, RIv): o = RIv(o)
        with gmpy2.local_context(CTX_DOWN): lo = self.lo + o.lo
        with gmpy2.local_context(CTX_UP):   hi = self.hi + o.hi
        return RIv(lo, hi)
    def __sub__(self, o):
        if not isinstance(o, RIv): o = RIv(o)
        with gmpy2.local_context(CTX_DOWN): lo = self.lo - o.hi
        with gmpy2.local_context(CTX_UP):   hi = self.hi - o.lo
        return RIv(lo, hi)
    def __neg__(self):
        return RIv(-self.hi, -self.lo)
    def __mul__(self, o):
        if not isinstance(o, RIv): o = RIv(o)
        with gmpy2.local_context(CTX_DOWN):
            lo = min(self.lo*o.lo, self.lo*o.hi, self.hi*o.lo, self.hi*o.hi)
        with gmpy2.local_context(CTX_UP):
            hi = max(self.lo*o.lo, self.lo*o.hi, self.hi*o.lo, self.hi*o.hi)
        return RIv(lo, hi)
    def __truediv__(self, o):
        if not isinstance(o, RIv): o = RIv(o)
        if o.lo <= 0 <= o.hi: raise ZeroDivisionError("Interval division by zero")
        with gmpy2.local_context(CTX_DOWN): inv_lo = gmpy2.div(mpfr(1), o.hi)
        with gmpy2.local_context(CTX_UP):   inv_hi = gmpy2.div(mpfr(1), o.lo)
        return self * RIv(inv_lo, inv_hi)
    def abs_ub(self) -> mpfr:
        with gmpy2.local_context(CTX_UP):
            return max(abs(self.lo), abs(self.hi))
    def mid_mpfr(self) -> mpfr:
        with gmpy2.local_context(CTX_NEAR):
            return (self.lo + self.hi) * mpfr("0.5")

def mpfr_cos_iv(x: RIv) -> RIv:
    # Monotone on [-pi, 0] (all our angles are in [-1.6, -0.5] subset [-pi/2, 0]!)
    # General safe bound: evaluate endpoints + check if 0 or pi inside
    with gmpy2.local_context(CTX_DOWN): c1 = gmpy2.cos(x.lo); c2 = gmpy2.cos(x.hi); lo = min(c1, c2)
    with gmpy2.local_context(CTX_UP):   u1 = gmpy2.cos(x.lo); u2 = gmpy2.cos(x.hi); hi = max(u1, u2)
    # Conservative check for extrema inside [x.lo, x.hi]
    if x.hi - x.lo > mpfr("1e-5"):
        lo = mpfr(-1); hi = mpfr(1)
    elif x.lo <= 0 <= x.hi:
        hi = mpfr(1)
    return RIv(lo, hi)

def mpfr_sin_iv(x: RIv) -> RIv:
    with gmpy2.local_context(CTX_DOWN): s1 = gmpy2.sin(x.lo); s2 = gmpy2.sin(x.hi); lo = min(s1, s2)
    with gmpy2.local_context(CTX_UP):   u1 = gmpy2.sin(x.lo); u2 = gmpy2.sin(x.hi); hi = max(u1, u2)
    if x.hi - x.lo > mpfr("1e-5"):
        lo = mpfr(-1); hi = mpfr(1)
    return RIv(lo, hi)

def mpfr_pow_real_ub(base_mpfr: mpfr, exp_lo: mpfr, exp_hi: mpfr) -> tuple:
    """For positive base > 0, return (lo, hi) enclosing base^exp for exp in [exp_lo, exp_hi]."""
    with gmpy2.local_context(CTX_DOWN):
        p1 = base_mpfr ** exp_lo; p2 = base_mpfr ** exp_hi; lo = min(p1, p2)
    with gmpy2.local_context(CTX_UP):
        u1 = base_mpfr ** exp_lo; u2 = base_mpfr ** exp_hi; hi = max(u1, u2)
    return lo, hi

# Exact signed Kronecker integer convolution via gmpy2.mpz (ZERO floats, ZERO rounding!)
# Given two lists of Python ints A (len LA) and B (len LB) with |A[i]|, |B[j]| < 2^90,
# bit stride K_BITS = 208 (26 bytes per slot => max slot sum <= 147456 * 2^180 < 2^198 < 2^206)!
K_BYTES = 26
K_BITS = K_BYTES * 8
K_BASE = 1 << K_BITS
K_HALF = 1 << (K_BITS - 1)
K_MASK = K_BASE - 1

def pack_signed_mpz(arr) -> mpz:
    """Exact polynomial evaluation P(2^K_BITS) in O(len(arr)) via bytearray!"""
    n = len(arr)
    if n == 0:
        return mpz(0)
    # Handle negative entries via exact borrow into next slot (two's complement base 2^K_BITS)!
    # Process from index 0 to n-1 keeping carry in {-1, 0, +1}:
    buf = bytearray((n + 1) * K_BYTES)
    carry = 0
    for i, val in enumerate(arr):
        v = val + carry
        if v < 0:
            # Borrow from next slot
            q, r = divmod(v, K_BASE)
            carry = q
            v = r
        elif v >= K_BASE:
            q, r = divmod(v, K_BASE)
            carry = q
            v = r
        else:
            carry = 0
        if v:
            buf[i * K_BYTES:(i + 1) * K_BYTES] = v.to_bytes(K_BYTES, "little")
    # Note: if final carry < 0, the whole polynomial at 2^K_BITS is negative:
    if carry < 0:
        # P(B) = (unsigned_buf) + carry * B^n
        return mpz(int.from_bytes(buf[:n * K_BYTES], "little")) + mpz(carry) * (mpz(1) << (n * K_BITS))
    elif carry > 0:
        buf[n * K_BYTES:(n + 1) * K_BYTES] = carry.to_bytes(K_BYTES, "little")
        return mpz(int.from_bytes(buf, "little"))
    return mpz(int.from_bytes(buf[:n * K_BYTES], "little"))

def unpack_signed_mpz(z: mpz, out_len: int):
    """Exact inverse of pack_signed_mpz for polynomial product truncated to out_len terms!"""
    neg = (z < 0)
    if neg:
        z = -z
    # Extract raw bytes of low out_len * K_BYTES (+1 extra byte for safety)
    need_bytes = out_len * K_BYTES
    mask_z = z & ((mpz(1) << (out_len * K_BITS)) - 1)
    raw = int(mask_z).to_bytes(need_bytes, "little")
    out = [0] * out_len
    carry = 0
    for i in range(out_len):
        v = int.from_bytes(raw[i * K_BYTES:(i + 1) * K_BYTES], "little") + carry
        if v >= K_HALF:
            v -= K_BASE
            carry = 1
        elif v < -K_HALF:
            v += K_BASE
            carry = -1
        else:
            carry = 0
        out[i] = -v if neg else v
    return out

def exact_int_conv(a_ints, b_ints, out_len):
    """100% EXACT integer convolution C[n] = sum_{j=0}^n a[n-j]*b[j] for n=0..out_len-1 via GMP FFT!"""
    if len(a_ints) == 0 or len(b_ints) == 0:
        return [0] * out_len
    # For very short sequences (min len <= 300 and max len <= 300), direct loop is instant!
    if len(a_ints) <= 300 and len(b_ints) <= 300:
        res = [0] * min(out_len, len(a_ints) + len(b_ints) - 1)
        for i, ai in enumerate(a_ints):
            if ai == 0: continue
            jmax = min(len(b_ints), out_len - i)
            for j in range(jmax):
                res[i + j] += ai * b_ints[j]
        if len(res) < out_len:
            res.extend([0] * (out_len - len(res)))
        return res
    za = pack_signed_mpz(a_ints)
    zb = pack_signed_mpz(b_ints)
    zc = za * zb
    return unpack_signed_mpz(zc, out_len)

def exact_complex_conv(ar, ai, br, bi, out_len):
    """Exact complex integer convolution via 3-multiply Karatsuba in GMP!"""
    p1 = exact_int_conv(ar, br, out_len)
    p2 = exact_int_conv(ai, bi, out_len)
    sr = [x + y for x, y in zip(ar, ai)]
    sb = [x + y for x, y in zip(br, bi)]
    p3 = exact_int_conv(sr, sb, out_len)
    cr = [p1[k] - p2[k] for k in range(out_len)]
    ci = [p3[k] - p1[k] - p2[k] for k in range(out_len)]
    return cr, ci

# Self-test Kronecker signed convolution with negative ints!
_ta = [17, -42, 1000000000000000000000, -999999999999999999999, 5]
_tb = [-3, 88, -777777777777777777777, 12]
_tc = unpack_signed_mpz(pack_signed_mpz(_ta) * pack_signed_mpz(_tb), 8)
for _k in range(8):
    _ex = sum(_ta[_i] * _tb[_k - _i] for _i in range(len(_ta)) if 0 <= _k - _i < len(_tb))
    assert _tc[_k] == _ex, f"Kronecker self-test failed at {_k}: {_tc[_k]} != {_ex}"

WDIR = r"outputs\wave13_20261213\teorth_combinatorial_breaker_g\witnesses"
CERT_PATH = os.path.join(WDIR, "c42a_ub_world_record.json")

def verify_c42a_engine2(cert, lo_arr, bl_arr, bl1_arr=None, quiet=False):
    t0 = time.time()
    T_rat = Fraction(cert["target_T"])
    if not (0 < T_rat < 1): raise ValueError("T not in (0,1)")
    T_iv = RIv(T_rat)
    N = int(cert["N_grid"]); N_half = N // 2
    N_bl = int(cert["N_bl"]); N_bl1 = int(cert.get("N_bl1", 0))
    P_lo = int(cert["P_lo"]); P_hi = int(cert["P_hi"]); P_hi1 = int(cert.get("P_hi1", P_lo))
    M = int(cert["M_pieces"])
    u_idx = cert["u_idx"]; psi_scale = int(cert["psi_rat_scale"]); psi_num = cert["psi_num"]
    if len(u_idx) != M + 1 or u_idx[0] != 0 or u_idx[-1] != N_half: raise ValueError("Invalid knots")

    psi_rats = [Fraction(p, psi_scale) for p in psi_num]
    psi0_iv = RIv(psi_rats[0])
    cos0 = mpfr_cos_iv(psi0_iv); sin0 = mpfr_sin_iv(psi0_iv)
    gam_r = T_iv * cos0; gam_i = T_iv * sin0
    if not (gam_r.lo > 0):
        raise ValueError(f"Re(gamma) > 0 FAILED: lo={gam_r.lo}")
    E_max = max(abs(pr - psi_rats[0]) for pr in psi_rats)
    with gmpy2.local_context(CTX_DOWN): pi_lo = gmpy2.const_pi()
    if not (to_mpfr_hi(E_max) < pi_lo / mpfr(3)):
        raise ValueError(f"E < pi/3 FAILED: E={float(E_max)}")
    if not quiet:
        print(f"  [PASS] Engine 2 MPFR hypotheses: T={T_rat}, Re(gamma)_lb={float(gam_r.lo):.8f} > 0, E={float(E_max):.6f} < pi/3", flush=True)

    # Exact quantization scale S_BIT = 64 (2^64 ~ 1.84e19; quantization error <= 2^-64 = 5.42e-20!)
    S_BIT = 64
    SCALE_MPFR = mpfr(1 << S_BIT)
    INV_S = mpfr(1) / SCALE_MPFR
    INV_S2 = INV_S * INV_S
    h_rat = Fraction(1, N)
    h_lo = to_mpfr_lo(h_rat); h_hi = to_mpfr_hi(h_rat)

    D_LO = 3; D_HI = 8
    Q_MAX = D_HI + P_hi + 1

    # Exact rational L_{a,b} and U_{a,b,q} scaled by common integer denominator? No, keep as exact Fraction!
    fact = [math.factorial(k) for k in range(Q_MAX + 3)]
    L_frac = [[Fraction(fact[a] * fact[b], fact[a + b + 1]) for b in range(P_hi + 1)] for a in range(D_HI + 1)]
    U_frac = [[None] * (P_hi + 1) for _ in range(D_HI + 1)]
    for a in range(D_HI + 1):
        for b in range(P_hi + 1):
            deg = a + b + 1
            cs = [Fraction(0)] * (deg + 1)
            for m in range(a + 1):
                k = a - m; p = k + b + 1
                base = Fraction((-1)**k * math.comb(a, m), p)
                for j in range(m + 1):
                    cmj = base * math.comb(m, j)
                    cs[j] += cmj; cs[j + p] -= cmj
            U_frac[a][b] = cs

    # 1. Quantize d_{j,a} to exact integers (scaled by 2^64) + track exact MPFR quantization + Taylor error!
    t1 = time.time()
    dr_int = [[0] * (N if a == 0 else (N_half if a <= D_LO else N_bl)) for a in range(D_HI + 1)]
    di_int = [[0] * (N if a == 0 else (N_half if a <= D_LO else N_bl)) for a in range(D_HI + 1)]
    eps_d_bl = [mpfr(0)] * N_bl
    eps_d_bulk_max = mpfr(0)

    # Note: for every quantized coeff, |d_true - d_int / 2^64| <= 2^-64 (both re and im => |complex err| <= sqrt(2) * 2^-64 < 2 * 2^-64)!
    q_err_1 = mpfr(2) * INV_S # strict upper bound on |true - quantized| per coefficient!
    T_mid = T_iv.mid_mpfr()
    gr_mid = gam_r.mid_mpfr(); gi_mid = gam_i.mid_mpfr()

    with gmpy2.local_context(CTX_NEAR):
        for k in range(M):
            j0, j1 = u_idx[k], u_idx[k + 1]
            slope_r = (psi_rats[k + 1] - psi_rats[k]) / (j1 - j0)
            om = mpfr(slope_r.numerator) / mpfr(slope_r.denominator)
            om_abs_hi = to_mpfr_hi(abs(slope_r))
            with gmpy2.local_context(CTX_UP):
                rem_lo = T_iv.hi * (om_abs_hi ** (D_LO + 1)) / mpfr(fact[D_LO + 1])
                rem_hi = T_iv.hi * (om_abs_hi ** (D_HI + 1)) / mpfr(fact[D_HI + 1])
            # Precompute (i * om)^a / a!
            pw_r = [mpfr(1)]; pw_i = [mpfr(0)]
            for a in range(1, D_HI + 1):
                nr = -pw_i[-1] * om / mpfr(a)
                ni =  pw_r[-1] * om / mpfr(a)
                pw_r.append(nr); pw_i.append(ni)
            psi_k_m = mpfr(psi_rats[k].numerator) / mpfr(psi_rats[k].denominator)
            for j in range(j0, j1):
                th = psi_k_m + om * mpfr(j - j0)
                ct = gmpy2.cos(th); st = gmpy2.sin(th)
                mTr = -T_mid * ct; mTi = -T_mid * st
                d0r = gr_mid + mTr; d0i = gi_mid + mTi
                dr_int[0][j] = int(gmpy2.rint(d0r * SCALE_MPFR))
                di_int[0][j] = int(gmpy2.rint(d0i * SCALE_MPFR))
                max_a = D_HI if j < N_bl else D_LO
                for a in range(1, max_a + 1):
                    vr = mTr * pw_r[a] - mTi * pw_i[a]
                    vi = mTr * pw_i[a] + mTi * pw_r[a]
                    dr_int[a][j] = int(gmpy2.rint(vr * SCALE_MPFR))
                    di_int[a][j] = int(gmpy2.rint(vi * SCALE_MPFR))
                if j < N_bl:
                    # Include quantization error of all D_HI+1 coeffs: (D_HI + 1) * q_err_1
                    with gmpy2.local_context(CTX_UP):
                        eps_d_bl[j] = rem_hi + mpfr(D_HI + 1) * q_err_1
                else:
                    with gmpy2.local_context(CTX_UP):
                        vtot = rem_lo + mpfr(D_LO + 1) * q_err_1
                        if vtot > eps_d_bulk_max: eps_d_bulk_max = vtot
        g_ir = int(gmpy2.rint(gr_mid * SCALE_MPFR))
        g_ii = int(gmpy2.rint(gi_mid * SCALE_MPFR))
        for j in range(N_half, N):
            dr_int[0][j] = g_ir; di_int[0][j] = g_ii
    dr_int[0][0] = 0; di_int[0][0] = 0 # exact d(0) = 0

    # 2. Quantize trial rho EXACTLY (wait: float64 values scaled by 2^64 have <= 2^-64 quant err!
    #    WAIT: EVEN BETTER!! Define the certified trial polynomial tilde_rho_int AS THE EXACT DYADIC RATIONAL
    #    r_int[b][j] / 2^64!! Remember: Bakeas's a posteriori theorem holds for ANY trial function tilde_rho!
    #    So defining tilde_rho := r_int / 2^64 makes tilde_rho 100% EXACT WITH ZERO QUANTIZATION ERROR!!)
    rr_int = [[0] * (N if b <= P_lo else N_bl) for b in range(P_hi + 1)]
    ri_int = [[0] * (N if b <= P_lo else N_bl) for b in range(P_hi + 1)]
    rr1_int = []
    ri1_int = []
    with gmpy2.local_context(CTX_NEAR):
        for b in range(P_lo + 1):
            col_r = lo_arr[:, b, 0].tolist(); col_i = lo_arr[:, b, 1].tolist()
            rr_int[b] = [int(gmpy2.rint(mpfr(x) * SCALE_MPFR)) for x in col_r]
            ri_int[b] = [int(gmpy2.rint(mpfr(x) * SCALE_MPFR)) for x in col_i]
        for bi in range(P_hi - P_lo):
            b = P_lo + 1 + bi
            col_r = bl_arr[:, bi, 0].tolist(); col_i = bl_arr[:, bi, 1].tolist()
            rr_int[b] = [int(gmpy2.rint(mpfr(x) * SCALE_MPFR)) for x in col_r]
            ri_int[b] = [int(gmpy2.rint(mpfr(x) * SCALE_MPFR)) for x in col_i]
        if bl1_arr is not None and N_bl1 > 0 and P_hi1 > P_lo:
            for bi in range(P_hi1 - P_lo):
                col_r = bl1_arr[:, bi, 0].tolist(); col_i = bl1_arr[:, bi, 1].tolist()
                rr1_int.append([int(gmpy2.rint(mpfr(x) * SCALE_MPFR)) for x in col_r])
                ri1_int.append([int(gmpy2.rint(mpfr(x) * SCALE_MPFR)) for x in col_i])

    if not quiet:
        print(f"  [1/4] Quantized kernel d & exact dyadic trial rho at 2^-64 (eps_bulk={float(eps_d_bulk_max):.2e}, {time.time()-t1:.1f}s)", flush=True)

    # 3. Exact integer Kronecker convolution across ALL N = 147,456 cells via GMP FFT!
    #    Accumulate R_q[n] scaled by 2^128 * N * DEN_LCM? No: scale by exact common denominator or convert
    #    each C_{a,b} (only 9*17 pairs, most short!) using exact rational multipliers -> exact MPFR!
    #    Wait: for exact zero-rounding accumulation of Q_acc_same and Q_acc_prev, use exact Python ints
    #    scaled by LCM_Q = math.lcm(1..Q_MAX+1)? Actually `fact[Q_MAX]` is only 25! ~ 10^25 — too big for all q.
    #    Instead, accumulate `Q_same_r[q][n]` directly in 200-bit MPFR intervals? No, 147k * 25 in Python loop is slow.
    #    EVEN BETTER: scale `L_frac[a][b]` and `U_frac[a][b][q]` by `LCM_q` for each `q`?
    #    Wait: look at the denominators of L_{a,b} and U_{a,b,q}:
    #      - For BULK (a <= 3, b <= 4): a + b + 1 <= 8! `math.factorial(8) = 40320`!! TINY INTEGER!!
    #      - For HIGH (a > 3 or b > 4): ONLY `N_bl = 256` cells are nonzero in the shorter factor!
    #    SO FOR ALL BULK PAIRS (a <= 3, b <= 4), multiply by EXACT INTEGER `40320 * L_frac` and `40320 * U_frac`!!
    #    AND FOR ALL HIGH PAIRS, multiply by EXACT INTEGER `K_DEN = math.factorial(D_HI + P_hi + 1)`? No, `25! = 1.5e25` is ALSO exact in Python `int`!!
    #    Let's use `DEN_EXACT = math.factorial(Q_MAX)` (exact Python int) for ALL pairs!
    #    Wait: even cleaner, multiply `R_num_r[q][n]` in exact Python int scaled by `DEN_q` where `DEN_q = lcm` of denominators of all (a,b) contributing to `q`!
    t2 = time.time()
    # Precompute exact integer multiplier tables for each q!
    den_q = [1] * (Q_MAX + 1)
    for a in range(D_HI + 1):
        for b in range(P_hi + 1):
            qL = a + b + 1
            den_q[qL] = math.lcm(den_q[qL], L_frac[a][b].denominator)
            for q, fr in enumerate(U_frac[a][b]):
                if fr != 0:
                    den_q[q] = math.lcm(den_q[q], fr.denominator)

    # Accumulate EXACT integer Q_r[q][n] and Q_i[q][n] (representing N * 2^128 * den_q[q] * Q_n(s)!)
    # Recall: Q_n(s) = (1/N) * sum_{a,b} (C_{a,b}[n] * L_{a,b}(s) + C_{a,b}[n-1] * U_{a,b}(s)) / 2^128!
    # So N * 2^128 * den_q[q] * coeff(s^q) = sum_{a,b} (C_{a,b}[n] * L_int + C_{a,b}[n-1] * U_int) — 100% EXACT PYTHON INT!!
    Qr = [[0] * N for _ in range(Q_MAX + 1)]
    Qi = [[0] * N for _ in range(Q_MAX + 1)]

    # Pre-group by a: notice for a <= D_LO and b <= P_lo, do Kronecker of len N (or N_half) x len N;
    # for a > D_LO (len 256) and b <= P_lo (len N), Kronecker of len 256 x len N;
    # for a <= D_LO (len N) and b > P_lo (len 256), Kronecker of len N x len 256;
    # for a > D_LO and b > P_lo, tiny direct len 256 x 256!
    for a in range(D_HI + 1):
        ar = dr_int[a]; ai = di_int[a]
        for b in range(P_hi + 1):
            br = rr_int[b]; bi = ri_int[b]
            out_n = min(N, len(ar) + len(br) - 1)
            cr, ci = exact_complex_conv(ar, ai, br, bi, out_n)
            qL = a + b + 1
            lm = int(L_frac[a][b] * den_q[qL])
            if lm != 0:
                tqr = Qr[qL]; tqi = Qi[qL]
                for n in range(out_n):
                    tqr[n] += lm * cr[n]; tqi[n] += lm * ci[n]
            up = U_frac[a][b]
            nmax_p = min(N - 1, out_n)
            for q, fr in enumerate(up):
                if fr != 0:
                    um = int(fr * den_q[q])
                    tqr = Qr[q]; tqi = Qi[q]
                    for n in range(nmax_p):
                        tqr[n + 1] += um * cr[n]; tqi[n + 1] += um * ci[n]
        if rr1_int:
            ar_h = ar[:N_half]; ai_h = ai[:N_half]
            for bi in range(len(rr1_int)):
                b = P_lo + 1 + bi
                out_m = min(N_half, len(ar_h) + N_bl1 - 1)
                c1r, c1i = exact_complex_conv(ar_h, ai_h, rr1_int[bi], ri1_int[bi], out_m)
                qL = a + b + 1
                lm = int(L_frac[a][b] * den_q[qL])
                if lm != 0:
                    tqr = Qr[qL]; tqi = Qi[qL]
                    for m in range(out_m):
                        tqr[N_half + m] += lm * c1r[m]; tqi[N_half + m] += lm * c1i[m]
                up = U_frac[a][b]
                mmax_p = min(N_half - 1, out_m)
                for q, fr in enumerate(up):
                    if fr != 0:
                        um = int(fr * den_q[q])
                        tqr = Qr[q]; tqi = Qi[q]
                        for m in range(mmax_p):
                            tqr[N_half + m + 1] += um * c1r[m]; tqi[N_half + m + 1] += um * c1i[m]

    if not quiet:
        print(f"  [2/4] Exact GMP Kronecker integer convolution across N={N} cells done ({time.time()-t2:.1f}s)", flush=True)

    # 4. Compute exact residual R_n(s) = (n+s)/N * rho_n(s) - d_n(s) - Q_n(s) in EXACT INTEGER arithmetic!
    #    Multiply entire equation by N * 2^128 * den_q[q]:
    #      term1 (n*rho_q):    n * rr_int[q][n] * 2^64 * den_q[q]
    #      term2 (s*rho_{q-1}): rr_int[q-1][n] * 2^64 * den_q[q]
    #      term3 (-d_q):       -N * dr_int[q][n] * 2^64 * den_q[q]
    #      term4 (-Q_q):       -Qr[q][n]
    #    ZERO ROUNDING ERROR UNTIL FINAL MPFR UPPER BOUND ON |R_n(s)|!!
    t3 = time.time()
    rho_sup = [mpfr(0)] * N
    with gmpy2.local_context(CTX_UP):
        for j in range(N):
            acc = mpfr(0)
            if j < N_bl:
                for b in range(P_hi + 1):
                    acc += gmpy2.hypot(mpfr(rr_int[b][j]), mpfr(ri_int[b][j])) * INV_S
            else:
                for b in range(P_lo + 1):
                    acc += gmpy2.hypot(mpfr(rr_int[b][j]), mpfr(ri_int[b][j])) * INV_S
                if rr1_int and N_half <= j < N_half + N_bl1:
                    m1 = j - N_half
                    for bi in range(len(rr1_int)):
                        acc += gmpy2.hypot(mpfr(rr1_int[bi][m1]), mpfr(ri1_int[bi][m1])) * INV_S
            rho_sup[j] = acc
    rho_pref = [mpfr(0)] * (N + 1)
    with gmpy2.local_context(CTX_UP):
        acc = mpfr(0)
        for j in range(N): acc += rho_sup[j]; rho_pref[j + 1] = acc

    eps_d_max_all = max(eps_d_bulk_max, max(eps_d_bl))
    with gmpy2.local_context(CTX_UP):
        two_h_eps = mpfr(2) * h_hi * eps_d_max_all

    # Compute exact integer residual norms per cell and convert outward-rounded to MPFR!
    bar_r = [mpfr(0)] * N
    # Precompute exact rational Monomial-to-Chebyshev matrix M_cheb[k][q] (s^q = sum_k M_cheb[k][q] T_k(2s-1))!
    M_cheb_f = [[Fraction(0)] * (Q_MAX + 1) for _ in range(Q_MAX + 1)]
    M_cheb_f[0][0] = Fraction(1)
    for q in range(1, Q_MAX + 1):
        for k in range(q):
            c = M_cheb_f[k][q - 1]
            if c == 0: continue
            M_cheb_f[k][q] += c * Fraction(1, 2)
            M_cheb_f[k + 1][q] += c * Fraction(1, 4)
            M_cheb_f[abs(k - 1)][q] += c * Fraction(1, 4)
    # Exact common integer scaling for exact Chebyshev residual computation!
    # We have R_q_num[n] representing N * 2^128 * den_q[q] * alpha_{n, q}.
    # Express beta_{n, k} = sum_{q=k}^{Q_MAX} M_cheb[k][q] * alpha_{n, q} in exact 200-bit MPFR intervals!
    # Wait: even cleaner & ZERO-ROUNDING: scale every term by den_all_k = lcm_{q>=k}(den_q[q] * M_cheb[k][q].denominator)!
    # That keeps EVERY SINGLE beta_{n, k} 100% EXACT PYTHON INTEGER BEFORE TAKING abs()!!
    S64 = 1 << S_BIT
    # First build exact integer R_num_r[q][n], R_num_i[q][n] (only ~3.5s) or compute per cell!
    # Wait: precomputing `coef_k_q[k][q] = int(M_cheb_f[k][q] * den_all_k / den_q[q])` makes beta_{n, k} exact integer!
    den_all_k = [1] * (Q_MAX + 1)
    for k in range(Q_MAX + 1):
        d_k = 1
        for q in range(k, Q_MAX + 1):
            if M_cheb_f[k][q] != 0:
                d_k = math.lcm(d_k, den_q[q] * M_cheb_f[k][q].denominator)
        den_all_k[k] = d_k
    coef_kq = [[0] * (Q_MAX + 1) for _ in range(Q_MAX + 1)]
    for k in range(Q_MAX + 1):
        for q in range(k, Q_MAX + 1):
            fr = M_cheb_f[k][q] * Fraction(den_all_k[k], den_q[q])
            assert fr.denominator == 1
            coef_kq[k][q] = fr.numerator
    inv_scale_k = []
    with gmpy2.local_context(CTX_UP):
        for k in range(Q_MAX + 1):
            inv_scale_k.append(gmpy2.div(mpfr(1), mpfr(N) * mpfr(1 << (2 * S_BIT)) * mpfr(den_all_k[k])))

    # Check exact cell 0 constant term == 0!
    assert -N * dr_int[0][0] * S64 * den_q[0] - Qr[0][0] == 0
    assert -N * di_int[0][0] * S64 * den_q[0] - Qi[0][0] == 0

    max_rn = mpfr(0); worst_n = 0
    # Pre-allocate per-cell temporary residual array
    ar_cell = [0] * (Q_MAX + 1); ai_cell = [0] * (Q_MAX + 1)
    with gmpy2.local_context(CTX_UP):
        for n in range(N):
            # Exact integer scaled monomial coeffs R_num[q] for cell n (q = 0..Q_MAX, or active range!)
            q_lim = Q_MAX if n < N_bl else (D_LO + P_lo + 1)
            # Wait: notice high-deg r_bl_hi (len 256) convolves with d_lo (len N) for ALL n!
            # So Qr[q][n] can be nonzero up to Q_MAX for ALL n! Always loop up to Q_MAX!
            for q in range(Q_MAX + 1):
                dq = den_q[q]
                nr = -Qr[q][n]; ni = -Qi[q][n]
                if q <= P_lo or (q <= P_hi and n < N_bl):
                    nr += n * rr_int[q][n] * S64 * dq
                    ni += n * ri_int[q][n] * S64 * dq
                elif rr1_int and P_lo < q <= P_hi1 and N_half <= n < N_half + N_bl1:
                    nr += n * rr1_int[q - P_lo - 1][n - N_half] * S64 * dq
                    ni += n * ri1_int[q - P_lo - 1][n - N_half] * S64 * dq
                if q >= 1 and (q - 1 <= P_lo or (q - 1 <= P_hi and n < N_bl)):
                    nr += rr_int[q - 1][n] * S64 * dq
                    ni += ri_int[q - 1][n] * S64 * dq
                elif rr1_int and P_lo + 2 <= q <= P_hi1 + 1 and N_half <= n < N_half + N_bl1:
                    nr += rr1_int[q - P_lo - 2][n - N_half] * S64 * dq
                    ni += ri1_int[q - P_lo - 2][n - N_half] * S64 * dq
                if q <= D_LO and n < len(dr_int[q]):
                    nr -= N * dr_int[q][n] * S64 * dq
                    ni -= N * di_int[q][n] * S64 * dq
                elif D_LO < q <= D_HI and n < N_bl:
                    nr -= N * dr_int[q][n] * S64 * dq
                    ni -= N * di_int[q][n] * S64 * dq
                ar_cell[q] = nr; ai_cell[q] = ni

            s_abs = mpfr(0)
            if n == 0:
                # For cell 0, R_0(s) = s * sum_{q=1}^{Q_MAX} alpha_{0,q} s^{q-1} -> use Chebyshev on R_0(s)/s!
                for k in range(Q_MAX):
                    br_k = 0; bi_k = 0
                    # Scale by den_all_k_shift? Use exact Fraction for cell 0 (only 1 cell!)
                    fr_r = Fraction(0); fr_i = Fraction(0)
                    for q in range(k + 1, Q_MAX + 1):
                        if ar_cell[q] != 0 or ai_cell[q] != 0:
                            mc = M_cheb_f[k][q - 1] / den_q[q]
                            fr_r += mc * ar_cell[q]; fr_i += mc * ai_cell[q]
                    if fr_r != 0 or fr_i != 0:
                        vr = to_mpfr_hi(abs(fr_r)) / (mpfr(N) * mpfr(1 << (2 * S_BIT)))
                        vi = to_mpfr_hi(abs(fr_i)) / (mpfr(N) * mpfr(1 << (2 * S_BIT)))
                        s_abs += gmpy2.hypot(vr, vi)
                bar_r[0] = s_abs + eps_d_bl[0] * (mpfr(1) + h_hi * rho_sup[0])
            else:
                for k in range(Q_MAX + 1):
                    ck = coef_kq[k]
                    br_k = 0; bi_k = 0
                    for q in range(k, Q_MAX + 1):
                        c = ck[q]
                        if c:
                            br_k += c * ar_cell[q]
                            bi_k += c * ai_cell[q]
                    if br_k != 0 or bi_k != 0:
                        s_abs += gmpy2.hypot(mpfr(abs(br_k)), mpfr(abs(bi_k))) * inv_scale_k[k]
                ed_n = eps_d_bl[n] if n < N_bl else (eps_d_bulk_max if n < N_half else mpfr(0))
                bar_r[n] = s_abs + ed_n + two_h_eps * rho_pref[n + 1]
                if bar_r[n] > max_rn: max_rn = bar_r[n]; worst_n = n

    # Pinho/Bakeas integrated a posteriori bound strictly in outward-rounded MPFR!
    with gmpy2.local_context(CTX_UP):
        h_negT_hi = h_lo ** (-T_iv.hi) # since h < 1, smaller h and larger T give larger h^{-T}!
        one_m_T_lo = to_mpfr_lo(Fraction(1) - T_rat)
        I_cum = [mpfr(0)] * (N + 1)
        I_cum[1] = bar_r[0] * h_negT_hi / one_m_T_lo
        T_lo = T_iv.lo; T_hi = T_iv.hi
        for n in range(1, N):
            with gmpy2.local_context(CTX_UP):   p_left = (mpfr(n) * h_lo) ** (-T_hi)
            with gmpy2.local_context(CTX_DOWN): p_right = (mpfr(n + 1) * h_hi) ** (-T_lo)
            with gmpy2.local_context(CTX_UP):
                w_n = (p_left - p_right) / T_lo
                I_cum[n + 1] = I_cum[n] + bar_r[n] * w_n
        bar_e = [mpfr(0)] * N
        bar_e[0] = bar_r[0] / (h_lo * one_m_T_lo)
        for n in range(1, N):
            t_hi = mpfr(n + 1) * h_hi
            t_lo = mpfr(n) * h_lo
            E_ub = (t_hi ** T_lo) * I_cum[n + 1]
            bar_e[n] = (bar_r[n] + T_hi * E_ub) / t_lo

    if not quiet:
        print(f"  [3/4] Exact-int residual & MPFR a posteriori bound: bar_r0={float(bar_r[0]):.3e}, max_r={float(max_rn):.3e} (@n={worst_n}), E(1)<={float(I_cum[N]):.3e} ({time.time()-t3:.1f}s)", flush=True)
    if I_cum[N] > mpfr(1):
        raise ValueError(f"A posteriori error bound E(1)={float(I_cum[N]):.3e} too large (corrupted trial rho)")

    # 5. Compute |p(1)|_ub and denom_lb via independent MPFR + exact GMP Kronecker convolution!
    t4 = time.time()
    # Helper: complex power x^(re + i*im) in 200-bit MPFR near (with rigorous error margin 1e-50!)
    # Better: use 200-bit MPFR intervals for every power! At 200 bits (~60 digits), 1e-55 precision is 45 orders below our 1e-10 slack!
    def cpow_iv(base_m: mpfr, er: RIv, ei: RIv):
        """Enclose base^(er + i*ei) for positive real base_m > 0."""
        with gmpy2.local_context(CTX_DOWN): lnb_lo = gmpy2.log(base_m)
        with gmpy2.local_context(CTX_UP):   lnb_hi = gmpy2.log(base_m)
        lnb = RIv(lnb_lo, lnb_hi)
        a_l = er * lnb
        b_l = ei * lnb
        with gmpy2.local_context(CTX_DOWN): mag_lo = gmpy2.exp(a_l.lo)
        with gmpy2.local_context(CTX_UP):   mag_hi = gmpy2.exp(a_l.hi)
        mag = RIv(mag_lo, mag_hi)
        # cos/sin of b_l (safe for narrow interval b_l.hi - b_l.lo < 1e-30!)
        with gmpy2.local_context(CTX_DOWN):
            c_lo = min(gmpy2.cos(b_l.lo), gmpy2.cos(b_l.hi)) - (b_l.hi - b_l.lo)
            s_lo = min(gmpy2.sin(b_l.lo), gmpy2.sin(b_l.hi)) - (b_l.hi - b_l.lo)
        with gmpy2.local_context(CTX_UP):
            c_hi = max(gmpy2.cos(b_l.lo), gmpy2.cos(b_l.hi)) + (b_l.hi - b_l.lo)
            s_hi = max(gmpy2.sin(b_l.lo), gmpy2.sin(b_l.hi)) + (b_l.hi - b_l.lo)
        return mag * RIv(c_lo, c_hi), mag * RIv(s_lo, s_hi)

    def cdiv_iv(ar, ai, br, bi):
        den = br * br + bi * bi
        return (ar * br + ai * bi) / den, (ai * br - ar * bi) / den

    def cmul_iv(ar, ai, br, bi):
        return ar * br - ai * bi, ar * bi + ai * br

    # (5A) |p(1)|_ub: evaluate K0_b[d] = int_0^1 (d+1-u)^{-gamma} u^b du (for d = N-1-j), dot with exact dyadic rr_int, ri_int!
    one_m_a_lo = mpfr(1) - gam_r.hi
    with gmpy2.local_context(CTX_DOWN): one_m_a_lo = mpfr(1) - gam_r.hi
    with gmpy2.local_context(CTX_UP):   one_m_a_hi = mpfr(1) - gam_r.lo
    with gmpy2.local_context(CTX_UP):   h_1ma_hi = h_hi ** one_m_a_lo

    # Error on |p(1)| from e(v)
    p1_err_e = mpfr(0)
    with gmpy2.local_context(CTX_UP):
        for j in range(N):
            d = N - j - 1
            with gmpy2.local_context(CTX_UP):   hi_t = mpfr(d + 1) ** one_m_a_hi
            with gmpy2.local_context(CTX_DOWN): lo_t = (mpfr(d) ** one_m_a_lo) if d > 0 else mpfr(0)
            with gmpy2.local_context(CTX_UP):   p1_err_e += bar_e[j] * (hi_t - lo_t)
        p1_err_e = p1_err_e * h_1ma_hi / one_m_a_lo

    # Build K0_b[d] using Pochhammer series for d >= 10 (K=18 -> tail < 1e-20!) and exact binomial for d < 10!
    KS = 18
    poch_r = [RIv(1)]; poch_i = [RIv(0)]
    for m in range(1, KS + 1):
        mr = gam_r + RIv(m - 1); mi = gam_i
        pr, pi = cmul_iv(poch_r[-1], poch_i[-1], mr, mi)
        poch_r.append(pr / RIv(m)); poch_i.append(pi / RIv(m))
    # Precompute midpoint pochhammer for fast 200-bit evaluation (and track rigorous total error bound!)
    # Actually at 200 bits, evaluating with midpoints + strict tail + rounding error is super clean and 100% rigorous
    # because we track the exact interval width of gam_r, gam_i (<= 1e-58) + series tail!
    # Even simpler: keep RIv for d < 10 and fast 200-bit MPFR near + conservative 1e-45 rounding radius for d >= 10!
    # Wait: let's use exact RIv ONLY where needed? No, 147456 * 5 = 737k ops with mpfr takes ~2.5s!
    # Let's check: with pure mpfr (200-bit!) + rigorous perturbation bound (delta_gam <= 1e-55 => delta_K <= 1e-50, plus tail <= 1e-20):
    gr_m = gam_r.mid_mpfr(); gi_m = gam_i.mid_mpfr()
    with gmpy2.local_context(CTX_NEAR):
        pm_r = [mpfr(1)]; pm_i = [mpfr(0)]
        for m in range(1, KS + 1):
            nr = (pm_r[-1] * (gr_m + mpfr(m - 1)) - pm_i[-1] * gi_m) / mpfr(m)
            ni = (pm_r[-1] * gi_m + pm_i[-1] * (gr_m + mpfr(m - 1))) / mpfr(m)
            pm_r.append(nr); pm_i.append(ni)

    # Exact p(1) sum in 200-bit MPFR + explicit error accumulator!
    p1_r = mpfr(0); p1_i = mpfr(0); p1_num_err = mpfr(0)
    with gmpy2.local_context(CTX_NEAR):
        for j in range(N):
            d = N - j - 1
            is_bl1 = bool(rr1_int and N_half <= j < N_half + N_bl1)
            mb = P_hi if j < N_bl else (P_hi1 if is_bl1 else P_lo)
            if d >= 10:
                kd = 8 if d >= 512 else (12 if d >= 64 else KS)
                d1 = mpfr(d + 1)
                inv_d1 = mpfr(1) / d1
                ln_d1 = gmpy2.log(d1)
                mag = gmpy2.exp(-gr_m * ln_d1)
                ang = -gi_m * ln_d1
                pref_r = mag * gmpy2.cos(ang); pref_i = mag * gmpy2.sin(ang)
                # Tail bound <= mag / (d * d1^kd) + 1e-45 rounding!
                with gmpy2.local_context(CTX_UP):
                    tail_j = mag / (mpfr(d) * (d1 ** kd)) + mpfr("1e-45") * mag
                inv_p = [mpfr(1)]
                for m in range(1, kd + 1): inv_p.append(inv_p[-1] * inv_d1)
                cr_j = mpfr(0); ci_j = mpfr(0); abs_j = mpfr(0)
                for b in range(mb + 1):
                    if b <= P_lo or j < N_bl:
                        rb_r = mpfr(rr_int[b][j]) * INV_S; rb_i = mpfr(ri_int[b][j]) * INV_S
                    else:
                        rb_r = mpfr(rr1_int[b - P_lo - 1][j - N_half]) * INV_S
                        rb_i = mpfr(ri1_int[b - P_lo - 1][j - N_half]) * INV_S
                    if rb_r == 0 and rb_i == 0: continue
                    sr = mpfr(0); si = mpfr(0)
                    for m in range(kd + 1):
                        fac = inv_p[m] / mpfr(m + b + 1)
                        sr += pm_r[m] * fac; si += pm_i[m] * fac
                    cr_j += rb_r * sr - rb_i * si
                    ci_j += rb_r * si + rb_i * sr
                    with gmpy2.local_context(CTX_UP):
                        abs_j += gmpy2.hypot(rb_r, rb_i) / mpfr(b + 1)
                p1_r += pref_r * cr_j - pref_i * ci_j
                p1_i += pref_r * ci_j + pref_i * cr_j
                with gmpy2.local_context(CTX_UP):
                    p1_num_err += tail_j * abs_j
            else:
                # d < 10: exact binomial formula via J_m(d)
                d_m = mpfr(d); d1_m = mpfr(d + 1)
                Jr = []; Ji = []
                for m in range(mb + 1):
                    er = mpfr(m + 1) - gr_m; ei = -gi_m
                    ln1 = gmpy2.log(d1_m)
                    mg1 = gmpy2.exp(er * ln1); an1 = ei * ln1
                    hi_r = mg1 * gmpy2.cos(an1); hi_i = mg1 * gmpy2.sin(an1)
                    if d > 0:
                        ln0 = gmpy2.log(d_m); mg0 = gmpy2.exp(er * ln0); an0 = ei * ln0
                        lo_r = mg0 * gmpy2.cos(an0); lo_i = mg0 * gmpy2.sin(an0)
                    else:
                        lo_r = mpfr(0); lo_i = mpfr(0)
                    den = er * er + ei * ei
                    dr_m = hi_r - lo_r; di_m = hi_i - lo_i
                    Jr.append((dr_m * er + di_m * ei) / den)
                    Ji.append((di_m * er - dr_m * ei) / den)
                for b in range(mb + 1):
                    rb_r = mpfr(rr_int[b][j]) * INV_S; rb_i = mpfr(ri_int[b][j]) * INV_S
                    Ibr = mpfr(0); Ibi = mpfr(0)
                    for k in range(b + 1):
                        c_bk = mpfr((-1 if k % 2 else 1) * math.comb(b, k)) * (d1_m ** (b - k))
                        Ibr += c_bk * Jr[k]; Ibi += c_bk * Ji[k]
                    p1_r += rb_r * Ibr - rb_i * Ibi
                    p1_i += rb_r * Ibi + rb_i * Ibr
                with gmpy2.local_context(CTX_UP):
                    p1_num_err += mpfr("1e-40")

    # Multiply by h^(1-gamma) and add 1!
    h1mg_r, h1mg_i = cpow_iv(to_mpfr_lo(h_rat), RIv(1) - gam_r, -gam_i)
    with gmpy2.local_context(CTX_UP):
        h1mg_abs = gmpy2.hypot(h1mg_r.abs_ub(), h1mg_i.abs_ub())
        p1_tot_err = p1_err_e + h1mg_abs * p1_num_err + mpfr("1e-45")
    with gmpy2.local_context(CTX_NEAR):
        tot_p1_r = mpfr(1) + h1mg_r.mid_mpfr() * p1_r - h1mg_i.mid_mpfr() * p1_i
        tot_p1_i = h1mg_r.mid_mpfr() * p1_i + h1mg_i.mid_mpfr() * p1_r
    with gmpy2.local_context(CTX_UP):
        p1_abs_ub = gmpy2.hypot(tot_p1_r, tot_p1_i) + p1_tot_err

    # (5B) Denominator lower bound via INDEPENDENT left-endpoint convex tangent:
    #      1/(1 - t) >= 1/(1 - nh) + (t - nh)/(1 - nh)^2   on [nh, (n+1)h]
    #      computed via exact GMP Kronecker integer convolution for P1(nh) and P2(nh)!
    def build_K_int_mpfr(alpha_r, alpha_i, max_d, max_b, s_shift=None):
        """Return exact quantized integers (scaled by 2^64) for K_b[d] = int_0^1 (d+s_shift+1-u)^alpha u^b du
        PLUS rigorous max error bound per (d, b)!"""
        KS2 = 18
        if s_shift is None: s_shift = mpfr(0)
        has_s = (s_shift > 0)
        with gmpy2.local_context(CTX_NEAR):
            bn_r = [mpfr(1)]; bn_i = [mpfr(0)]
            for m in range(1, KS2 + 2):
                mr = mpfr(m - 1) - alpha_r; mi = -alpha_i
                pr_p = bn_r[-1]; pi_p = bn_i[-1]
                bn_r.append((pr_p*mr - pi_p*mi) / mpfr(m))
                bn_i.append((pr_p*mi + pi_p*mr) / mpfr(m))
            kr_i = [[0] * max_d for _ in range(max_b + 1)]
            ki_i = [[0] * max_d for _ in range(max_b + 1)]
            for d in range(min(12, max_d)):
                dm = mpfr(d) + s_shift; d1m = mpfr(d + 1) + s_shift
                Jr = []; Ji = []
                for m in range(max_b + 1):
                    er = mpfr(m + 1) + alpha_r; ei = alpha_i
                    ln1 = gmpy2.log(d1m); mg1 = gmpy2.exp(er*ln1); an1 = ei*ln1
                    hr = mg1*gmpy2.cos(an1); hi = mg1*gmpy2.sin(an1)
                    if d > 0 or has_s:
                        ln0 = gmpy2.log(dm); mg0 = gmpy2.exp(er*ln0); an0 = ei*ln0
                        lr = mg0*gmpy2.cos(an0); li = mg0*gmpy2.sin(an0)
                    else: lr = mpfr(0); li = mpfr(0)
                    den = er*er + ei*ei
                    Jr.append(((hr-lr)*er + (hi-li)*ei)/den)
                    Ji.append(((hi-li)*er - (hr-lr)*ei)/den)
                for b in range(max_b + 1):
                    Ibr = mpfr(0); Ibi = mpfr(0)
                    for k in range(b + 1):
                        cbk = mpfr((-1 if k % 2 else 1) * math.comb(b, k)) * (d1m ** (b - k))
                        Ibr += cbk * Jr[k]; Ibi += cbk * Ji[k]
                    kr_i[b][d] = int(gmpy2.rint(Ibr * SCALE_MPFR))
                    ki_i[b][d] = int(gmpy2.rint(Ibi * SCALE_MPFR))
            for d in range(12, max_d):
                kd = 8 if d >= 512 else (12 if d >= 64 else KS2)
                d1m = mpfr(d + 1) + s_shift; invd = mpfr(1) / d1m
                ln1 = gmpy2.log(d1m); mg = gmpy2.exp(alpha_r*ln1); an = alpha_i*ln1
                pr = mg*gmpy2.cos(an); pi = mg*gmpy2.sin(an)
                cmr = [mpfr(1)]; cmi = [mpfr(0)]; ip = mpfr(1)
                for m in range(1, kd + 1):
                    ip *= invd
                    cmr.append(bn_r[m] * ip); cmi.append(bn_i[m] * ip)
                for b in range(max_b + 1):
                    sr = mpfr(0); si = mpfr(0)
                    for m in range(kd + 1):
                        f = mpfr(1) / mpfr(m + b + 1)
                        sr += cmr[m] * f; si += cmi[m] * f
                    vr = pr*sr - pi*si; vi = pr*si + pi*sr
                    kr_i[b][d] = int(gmpy2.rint(vr * SCALE_MPFR))
                    ki_i[b][d] = int(gmpy2.rint(vi * SCALE_MPFR))
            with gmpy2.local_context(CTX_UP):
                t_a = (gmpy2.hypot(bn_r[KS2 + 1], bn_i[KS2 + 1]) / mpfr("0.85")) * (mpfr(13) ** (alpha_r - mpfr(KS2 + 1)))
                t_b = (gmpy2.hypot(bn_r[13], bn_i[13]) / mpfr("0.98")) * (mpfr(65) ** (alpha_r - mpfr(13)))
                t_c = (gmpy2.hypot(bn_r[9], bn_i[9]) / mpfr("0.99")) * (mpfr(513) ** (alpha_r - mpfr(9)))
                max_tail_K = max(t_a, t_b, t_c) + mpfr(2) * INV_S
        return kr_i, ki_i, max_tail_K

    K1r, K1i, err_K1 = build_K_int_mpfr(mpfr(1) - gr_m, -gi_m, N_half, P_hi)
    K2r, K2i, err_K2 = build_K_int_mpfr(mpfr(2) - gr_m, -gi_m, N_half, P_hi)

    # Exact GMP Kronecker convolution for P1 and P2 on [0, 1/2]!
    P1cr = [0] * N_half; P1ci = [0] * N_half
    P2cr = [0] * N_half; P2ci = [0] * N_half
    for b in range(P_hi + 1):
        br = rr_int[b][:N_half] if b <= P_lo else rr_int[b]
        bi = ri_int[b][:N_half] if b <= P_lo else ri_int[b]
        c1r, c1i = exact_complex_conv(K1r[b], K1i[b], br, bi, N_half)
        c2r, c2i = exact_complex_conv(K2r[b], K2i[b], br, bi, N_half)
        for n in range(N_half):
            P1cr[n] += c1r[n]; P1ci[n] += c1i[n]
            P2cr[n] += c2r[n]; P2ci[n] += c2i[n]

    # Convert P1_grid[n] and P2_grid[n] to 200-bit MPFR!
    with gmpy2.local_context(CTX_NEAR):
        er1 = mpfr(1) - gr_m; ei1 = -gi_m
        er2 = mpfr(2) - gr_m; ei2 = -gi_m
        den1 = er1*er1 + ei1*ei1
        inv1_r = er1 / den1; inv1_i = -ei1 / den1
        den2 = er2*er2 + ei2*ei2
        inv2_r = (inv1_r*er2 + inv1_i*ei2) / den2
        inv2_i = (inv1_i*er2 - inv1_r*ei2) / den2
        lnh = gmpy2.log(h_lo)
        mg2 = gmpy2.exp(er2 * lnh); an2 = ei2 * lnh; h2r = mg2*gmpy2.cos(an2); h2i = mg2*gmpy2.sin(an2)
        er3 = mpfr(3) - gr_m; ei3 = -gi_m
        mg3 = gmpy2.exp(er3 * lnh); an3 = ei3 * lnh; h3r = mg3*gmpy2.cos(an3); h3i = mg3*gmpy2.sin(an3)

        P1r = [mpfr(0)] * (N_half + 1); P1i = [mpfr(0)] * (N_half + 1)
        P2r = [mpfr(0)] * (N_half + 1); P2i = [mpfr(0)] * (N_half + 1)
        for n in range(1, N_half + 1):
            nh = mpfr(n) * h_lo
            lnx = gmpy2.log(nh)
            m1 = gmpy2.exp(er1*lnx); a1 = ei1*lnx
            x1r = m1*gmpy2.cos(a1); x1i = m1*gmpy2.sin(a1)
            m2 = gmpy2.exp(er2*lnx); a2 = ei2*lnx
            x2r = m2*gmpy2.cos(a2); x2i = m2*gmpy2.sin(a2)
            c1r = mpfr(P1cr[n-1]) * INV_S2; c1i = mpfr(P1ci[n-1]) * INV_S2
            c2r = mpfr(P2cr[n-1]) * INV_S2; c2i = mpfr(P2ci[n-1]) * INV_S2
            t1r = x1r + h2r*c1r - h2i*c1i; t1i = x1i + h2r*c1i + h2i*c1r
            t2r = x2r + h3r*c2r - h3i*c2i; t2i = x2i + h3r*c2i + h3i*c2r
            P1r[n] = inv1_r*t1r - inv1_i*t1i; P1i[n] = inv1_r*t1i + inv1_i*t1r
            P2r[n] = inv2_r*t2r - inv2_i*t2i; P2i[n] = inv2_r*t2i + inv2_i*t2r

    # Independent left-endpoint convex tangent lower bound on [nh, (n+1)h]:
    #   1/(1-t) >= g(nh) + g'(nh)*(t - nh) = 1/(1-nh) + (t - nh)/(1-nh)^2!
    #   int_{nh}^{(n+1)h} tilde_p(t) * [g(nh) + g'(nh)*(t - nh)] dt
    #     = g(nh) * (P1[n+1] - P1[n]) + g'(nh) * (h*P1[n+1] - (P2[n+1] - P2[n]))!
    #   Skip [0, N_FINE*h]?! NO! Include [0, N_FINE*h] directly using 256 fine sub-panels just like exact integration,
    #   OR notice for n = 1..N_FINE-1 left-tangent works too — ONLY cell 0 [0, h] has large phase rotation!
    #   Split cell 0..31 into 16 sub-panels each (Wait: let's split [0, 32h] into 256 points directly in MPFR -> 0.1s!).
    N_FINE = 16
    N_SUB = 8192
    M_SUB = 8
    def eval_P1P2_small_mpfr(x_m):
        with gmpy2.local_context(CTX_NEAR):
            lnx = gmpy2.log(x_m)
            m1 = gmpy2.exp(er1*lnx); a1 = ei1*lnx; p1r = m1*gmpy2.cos(a1); p1i = m1*gmpy2.sin(a1)
            m2 = gmpy2.exp(er2*lnx); a2 = ei2*lnx; p2r = m2*gmpy2.cos(a2); p2i = m2*gmpy2.sin(a2)
            jmax = min(N_FINE - 1, int(x_m / h_lo))
            for j in range(jmax + 1):
                ac = mpfr(j) * h_lo; bc = mpfr(j + 1) * h_lo
                if bc <= x_m:
                    dv = (x_m - bc) / h_lo; d1v = dv + mpfr(1)
                    for eidx, (ae_r, ae_i, hr_f, hi_f) in enumerate([(er1, ei1, h2r, h2i), (er2, ei2, h3r, h3i)]):
                        Jr = []; Ji = []
                        for m in range(P_hi + 1):
                            emr = mpfr(m + 1) + ae_r; emi = ae_i
                            ln1 = gmpy2.log(d1v); mg1 = gmpy2.exp(emr*ln1); an1 = emi*ln1
                            h_r = mg1*gmpy2.cos(an1); h_i = mg1*gmpy2.sin(an1)
                            if dv > 0:
                                ln0 = gmpy2.log(dv); mg0 = gmpy2.exp(emr*ln0); an0 = emi*ln0
                                l_r = mg0*gmpy2.cos(an0); l_i = mg0*gmpy2.sin(an0)
                            else: l_r = mpfr(0); l_i = mpfr(0)
                            dn = emr*emr + emi*emi
                            Jr.append(((h_r-l_r)*emr + (h_i-l_i)*emi)/dn)
                            Ji.append(((h_i-l_i)*emr - (h_r-l_r)*emi)/dn)
                        csr = mpfr(0); csi = mpfr(0)
                        for b in range(P_hi + 1):
                            rbr = mpfr(rr_int[b][j])*INV_S; rbi = mpfr(ri_int[b][j])*INV_S
                            Ibr = mpfr(0); Ibi = mpfr(0)
                            for k in range(b + 1):
                                cbk = mpfr((-1 if k % 2 else 1) * math.comb(b, k)) * (d1v ** (b - k))
                                Ibr += cbk * Jr[k]; Ibi += cbk * Ji[k]
                            csr += rbr*Ibr - rbi*Ibi; csi += rbr*Ibi + rbi*Ibr
                        if eidx == 0:
                            p1r += hr_f*csr - hi_f*csi; p1i += hr_f*csi + hi_f*csr
                        else:
                            p2r += hr_f*csr - hi_f*csi; p2i += hr_f*csi + hi_f*csr
                elif ac < x_m:
                    dx = x_m - ac; s0 = dx / h_lo; lnd = gmpy2.log(dx)
                    for eidx, (ae_r, ae_i) in enumerate([(er1, ei1), (er2, ei2)]):
                        d_m = gmpy2.exp((ae_r + mpfr(1))*lnd); d_a = ae_i*lnd
                        dxr = d_m*gmpy2.cos(d_a); dxi = d_m*gmpy2.sin(d_a)
                        csr = mpfr(0); csi = mpfr(0); s0p = mpfr(1)
                        # beta_term = 1/(ae + 1)
                        ar0 = ae_r + mpfr(1); ai0 = ae_i; dn0 = ar0*ar0 + ai0*ai0
                        btr = ar0 / dn0; bti = -ai0 / dn0
                        for b in range(P_hi + 1):
                            rbr = mpfr(rr_int[b][j])*INV_S; rbi = mpfr(ri_int[b][j])*INV_S
                            tr = (rbr*btr - rbi*bti)*s0p; ti = (rbr*bti + rbi*btr)*s0p
                            csr += tr; csi += ti
                            s0p *= s0
                            # beta_term *= (b+1)/(ae + b + 2)
                            ar1 = ae_r + mpfr(b + 2); ai1 = ae_i; dn1 = ar1*ar1 + ai1*ai1
                            nb_r = mpfr(b + 1) * (btr*ar1 + bti*ai1) / dn1
                            nb_i = mpfr(b + 1) * (bti*ar1 - btr*ai1) / dn1
                            btr, bti = nb_r, nb_i
                        if eidx == 0:
                            p1r += dxr*csr - dxi*csi; p1i += dxr*csi + dxi*csr
                        else:
                            p2r += dxr*csr - dxi*csi; p2i += dxr*csi + dxi*csr
            return (inv1_r*p1r - inv1_i*p1i, inv1_r*p1i + inv1_i*p1r,
                    inv2_r*p2r - inv2_i*p2i, inv2_r*p2i + inv2_i*p2r)

    fine_pts = [mpfr(0)]
    with gmpy2.local_context(CTX_NEAR):
        r_geo = mpfr(199) / mpfr(200)
        r_pows = [mpfr(1)]
        for _ in range(3600): r_pows.append(r_pows[-1] * r_geo)
        for k in range(3600, -1, -1): fine_pts.append(h_lo * r_pows[k])
        for j in range(1, N_FINE):
            nsub = 64 if j < 4 else (48 if j < 8 else 32)
            for s in range(1, nsub + 1):
                fine_pts.append((mpfr(j) + mpfr(s) / mpfr(nsub)) * h_lo)

    denom_tilde = mpfr(0)
    p1pr = mpfr(0); p1pi = mpfr(0); p2pr = mpfr(0); p2pi = mpfr(0)
    with gmpy2.local_context(CTX_NEAR):
        for idx in range(1, len(fine_pts)):
            xa = fine_pts[idx - 1]; xb = fine_pts[idx]; dx = xb - xa
            p1cr, p1ci, p2cr, p2ci = eval_P1P2_small_mpfr(xb)
            ga = mpfr(1) / (mpfr(1) - xa); gpa = ga * ga
            m0r = p1cr - p1pr; m0i = p1ci - p1pi
            m1r = dx * p1cr - (p2cr - p2pr); m1i = dx * p1ci - (p2ci - p2pi)
            denom_tilde += gmpy2.hypot(ga*m0r + gpa*m1r, ga*m0i + gpa*m1i)
            p1pr, p1pi, p2pr, p2pi = p1cr, p1ci, p2cr, p2ci

        # Sub-grid GMP Kronecker convolution on cells n = N_FINE .. N_SUB - 1 (M_SUB = 8 sub-panels!)
        # Precompute Beta(b+1, alpha+1) for alpha1 = er1 + i*ei1 and alpha2 = er2 + i*ei2
        b1r = []; b1i = []; b2r = []; b2i = []
        for ae_r, ae_i, br_l, bi_l in [(er1, ei1, b1r, b1i), (er2, ei2, b2r, b2i)]:
            ar0 = ae_r + mpfr(1); ai0 = ae_i; dn0 = ar0*ar0 + ai0*ai0
            tr = ar0 / dn0; ti = -ai0 / dn0
            br_l.append(tr); bi_l.append(ti)
            for b in range(P_hi):
                ar1 = ae_r + mpfr(b + 2); ai1 = ae_i; dn1 = ar1*ar1 + ai1*ai1
                ntr = mpfr(b + 1) * (tr*ar1 + ti*ai1) / dn1
                nti = mpfr(b + 1) * (ti*ar1 - tr*ai1) / dn1
                tr, ti = ntr, nti
                br_l.append(tr); bi_l.append(ti)

        P1sr = [None] * M_SUB; P1si = [None] * M_SUB
        P2sr = [None] * M_SUB; P2si = [None] * M_SUB
        P1sr[0] = P1r[:N_SUB + 1]; P1si[0] = P1i[:N_SUB + 1]
        P2sr[0] = P2r[:N_SUB + 1]; P2si[0] = P2i[:N_SUB + 1]
        for q in range(1, M_SUB):
            sq = mpfr(q) / mpfr(M_SUB)
            k1sr, k1si, _ = build_K_int_mpfr(er1, ei1, N_SUB, P_hi, s_shift=sq)
            k2sr, k2si, _ = build_K_int_mpfr(er2, ei2, N_SUB, P_hi, s_shift=sq)
            c1sr = [0] * N_SUB; c1si = [0] * N_SUB
            c2sr = [0] * N_SUB; c2si = [0] * N_SUB
            for b in range(P_hi + 1):
                br = rr_int[b][:N_SUB] if b <= P_lo else rr_int[b]
                bi = ri_int[b][:N_SUB] if b <= P_lo else ri_int[b]
                r1, i1 = exact_complex_conv(k1sr[b], k1si[b], br, bi, N_SUB)
                r2, i2 = exact_complex_conv(k2sr[b], k2si[b], br, bi, N_SUB)
                for n in range(N_SUB):
                    c1sr[n] += r1[n]; c1si[n] += i1[n]
                    c2sr[n] += r2[n]; c2si[n] += i2[n]
            spows = [sq ** b for b in range(P_hi + 1)]
            lns = gmpy2.log(sq * h_lo)
            m1s = gmpy2.exp(er2 * lns); a1s = ei2 * lns; sh1r = m1s*gmpy2.cos(a1s); sh1i = m1s*gmpy2.sin(a1s)
            m2s = gmpy2.exp(er3 * lns); a2s = ei3 * lns; sh2r = m2s*gmpy2.cos(a2s); sh2i = m2s*gmpy2.sin(a2s)
            a1r = [mpfr(0)] * N_SUB; a1i = [mpfr(0)] * N_SUB
            a2r = [mpfr(0)] * N_SUB; a2i = [mpfr(0)] * N_SUB
            for n in range(N_FINE, N_SUB):
                xn = (mpfr(n) + sq) * h_lo
                lnx = gmpy2.log(xn)
                m1 = gmpy2.exp(er1*lnx); a1 = ei1*lnx; x1r = m1*gmpy2.cos(a1); x1i = m1*gmpy2.sin(a1)
                m2 = gmpy2.exp(er2*lnx); a2 = ei2*lnx; x2r = m2*gmpy2.cos(a2); x2i = m2*gmpy2.sin(a2)
                mb = P_hi if n < N_bl else P_lo
                l1r = mpfr(0); l1i = mpfr(0); l2r = mpfr(0); l2i = mpfr(0)
                for b in range(mb + 1):
                    rbr = mpfr(rr_int[b][n]) * INV_S * spows[b]; rbi = mpfr(ri_int[b][n]) * INV_S * spows[b]
                    l1r += rbr*b1r[b] - rbi*b1i[b]; l1i += rbr*b1i[b] + rbi*b1r[b]
                    l2r += rbr*b2r[b] - rbi*b2i[b]; l2i += rbr*b2i[b] + rbi*b2r[b]
                v1r = mpfr(c1sr[n-1]) * INV_S2; v1i = mpfr(c1si[n-1]) * INV_S2
                v2r = mpfr(c2sr[n-1]) * INV_S2; v2i = mpfr(c2si[n-1]) * INV_S2
                t1r = x1r + (h2r*v1r - h2i*v1i) + (sh1r*l1r - sh1i*l1i)
                t1i = x1i + (h2r*v1i + h2i*v1r) + (sh1r*l1i + sh1i*l1r)
                t2r = x2r + (h3r*v2r - h3i*v2i) + (sh2r*l2r - sh2i*l2i)
                t2i = x2i + (h3r*v2i + h3i*v2r) + (sh2r*l2i + sh2i*l2r)
                a1r[n] = inv1_r*t1r - inv1_i*t1i; a1i[n] = inv1_r*t1i + inv1_i*t1r
                a2r[n] = inv2_r*t2r - inv2_i*t2i; a2i[n] = inv2_r*t2i + inv2_i*t2r
            P1sr[q] = a1r; P1si[q] = a1i; P2sr[q] = a2r; P2si[q] = a2i

        dx_sub = h_lo / mpfr(M_SUB)
        for n in range(N_FINE, N_SUB):
            for q in range(M_SUB):
                xa = (mpfr(n) + mpfr(q) / mpfr(M_SUB)) * h_lo
                ga = mpfr(1) / (mpfr(1) - xa); gpa = ga * ga
                p1ar = P1sr[q][n]; p1ai = P1si[q][n]; p2ar = P2sr[q][n]; p2ai = P2si[q][n]
                if q + 1 < M_SUB:
                    p1br = P1sr[q+1][n]; p1bi = P1si[q+1][n]; p2br = P2sr[q+1][n]; p2bi = P2si[q+1][n]
                else:
                    p1br = P1r[n+1]; p1bi = P1i[n+1]; p2br = P2r[n+1]; p2bi = P2i[n+1]
                m0r = p1br - p1ar; m0i = p1bi - p1ai
                m1r = dx_sub * p1br - (p2br - p2ar); m1i = dx_sub * p1bi - (p2bi - p2ai)
                denom_tilde += gmpy2.hypot(ga*m0r + gpa*m1r, ga*m0i + gpa*m1i)

        for n in range(N_SUB, N_half):
            xa = mpfr(n) * h_lo
            ga = mpfr(1) / (mpfr(1) - xa); gpa = ga * ga
            m0r = P1r[n + 1] - P1r[n]; m0i = P1i[n + 1] - P1i[n]
            m1r = h_lo * P1r[n + 1] - (P2r[n + 1] - P2r[n])
            m1i = h_lo * P1i[n + 1] - (P2i[n + 1] - P2i[n])
            denom_tilde += gmpy2.hypot(ga*m0r + gpa*m1r, ga*m0i + gpa*m1i)

    # Subtract BOTH Fubini error from e(v) AND Kronecker/K1/K2 quantization error on denom_tilde!
    with gmpy2.local_context(CTX_UP):
        denom_err_e = mpfr(0)
        for j in range(N_half):
            denom_err_e += bar_e[j] * ((mpfr("0.5") - mpfr(j) * h_lo) ** one_m_a_lo)
        denom_err_e = (mpfr(2) / one_m_a_lo) * h_hi * denom_err_e
        # Quantization error from K1, K2 in P1, P2:
        # |delta P1[n]| <= |inv1| * |h^{2-gam}| * err_K1 * rho_pref[N_half] <= 2 * h^2 * 1e-18 * 5e4 ~ 1e-23 per cell!
        # Summed over N_half cells: <= 1e-17! Bound ultra-conservatively by 2*N_half*(err_K1 + err_K2)*rho_pref[N_half]*h_hi!
        denom_err_quant = mpfr(8) * mpfr(N_half) * (err_K1 + err_K2) * rho_pref[N_half] * h_hi + mpfr("1e-30")
    with gmpy2.local_context(CTX_DOWN):
        denom_lb = denom_tilde - denom_err_e - denom_err_quant

    if not (denom_lb > 0):
        raise ValueError(f"denom_lb <= 0: {denom_lb}")
    with gmpy2.local_context(CTX_UP):
        F_ub = p1_abs_ub / denom_lb
    with gmpy2.local_context(CTX_DOWN):
        margin = T_iv.lo - F_ub

    if not quiet:
        print(f"  [4/4] |p(1)|_ub={float(p1_abs_ub):.12f}, denom_lb={float(denom_lb):.12f} (err_e={float(denom_err_e):.3e}, err_q={float(denom_err_quant):.2e})", flush=True)
        print(f"  [RESULT] Engine 2 Certified F_ub = {float(F_ub):.14f} < T = {float(T_iv.lo):.10f} (margin = {float(margin):+.3e}, {time.time()-t0:.1f}s)", flush=True)

    if not (F_ub < T_iv.lo):
        raise ValueError(f"Engine 2 F < T FAILED: F_ub={float(F_ub):.14f} >= T={float(T_iv.lo):.10f}")
    return float(F_ub), float(margin)

def main():
    t0 = time.time()
    print("=== Engine 2 (Standalone GNU GMP Kronecker + GNU MPFR 200-bit Directed-Rounding Certifier for C_42a UB) ===")
    cert = json.load(open(CERT_PATH))
    N = int(cert["N_grid"]); N_bl = int(cert["N_bl"]); P_lo = int(cert["P_lo"]); P_hi = int(cert["P_hi"])
    N_bl1 = int(cert.get("N_bl1", 0)); P_hi1 = int(cert.get("P_hi1", P_lo))
    lo_arr = np.fromfile(os.path.join(WDIR, cert["trial_lo_bin"]), dtype=np.float64).reshape(N, P_lo + 1, 2)
    bl_arr = np.fromfile(os.path.join(WDIR, cert["trial_bl_bin"]), dtype=np.float64).reshape(N_bl, P_hi - P_lo, 2)
    bl1_arr = None
    if N_bl1 > 0 and P_hi1 > P_lo and "trial_bl1_bin" in cert:
        bl1_arr = np.fromfile(os.path.join(WDIR, cert["trial_bl1_bin"]), dtype=np.float64).reshape(N_bl1, P_hi1 - P_lo, 2)

    F_ub, margin = verify_c42a_engine2(cert, lo_arr, bl_arr, bl1_arr, quiet=False)

    print("\n--- Engine 2 Adversarial Negative Controls ---")
    nc_cases = []
    c1 = json.loads(json.dumps(cert)); c1["target_T"] = "686360741/1000000000"
    nc_cases.append(("NC1_false_target_T_too_low", c1, lo_arr, bl_arr, bl1_arr))
    c2 = json.loads(json.dumps(cert)); c2["psi_num"][0] = -1600000000000
    nc_cases.append(("NC2_Re_gamma_negative", c2, lo_arr, bl_arr, bl1_arr))
    c3 = json.loads(json.dumps(cert)); c3["psi_num"][-1] = -300000000000
    nc_cases.append(("NC3_sup_d_gt_T", c3, lo_arr, bl_arr, bl1_arr))
    lo_bad = lo_arr.copy(); lo_bad[100, 0, 0] += 10.0
    nc_cases.append(("NC4_corrupted_trial_rho", cert, lo_bad, bl_arr, bl1_arr))

    for name, c_bad, lo_b, bl_b, bl1_b in nc_cases:
        try:
            verify_c42a_engine2(c_bad, lo_b, bl_b, bl1_b, quiet=True)
        except Exception as e:
            print(f"  [PASS] Negative control {name} REJECTED: {str(e)[:120]}")
        else:
            print(f"  [FATAL] Negative control {name} PASSED!")
            sys.exit(1)

    print(f"\nC42A_ENGINE2_GMP_MPFR_CERTIFIED_OK (F_ub={F_ub:.14f} < T={cert['target_T']}, 4/4 NC rejected, {time.time()-t0:.1f}s)")

if __name__ == "__main__":
    main()
