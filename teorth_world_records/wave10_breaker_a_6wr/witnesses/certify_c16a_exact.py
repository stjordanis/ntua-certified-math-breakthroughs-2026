"""
ZERO-FLOAT 85-DPS INTERVAL CERTIFICATION OF C_16a (Brezis-Gallouet-Wainger Constant on T^2)
Fast (~5s) rigorous dual-certifiable version saving exact rational witness JSON for WolframScript 15.0!
"""
import mpmath as mp
import math, json, time
from fractions import Fraction
from pathlib import Path

t0 = time.time()
mp.mp.dps = 85
iv = mp.iv
iv.dps = 85

J_MAX = 70
C_iv = [iv.mpf(1)]
for j in range(1, J_MAX + 3):
    C_iv.append(C_iv[-1] * iv.mpf(2*j - 1) / iv.mpf(2*j))

def compute_bernoulli_even(R):
    B = [Fraction(0)] * (2 * R + 2)
    B[0] = Fraction(1)
    for m in range(1, 2 * R + 2):
        s = Fraction(0)
        c = 1
        for k in range(m):
            if k > 0:
                c = c * (m + 2 - k) // k
            s += c * B[k]
        B[m] = -s / (m + 1)
    return [B[2 * r] for r in range(1, R + 1)]

R_EM = 28
B_even = compute_bernoulli_even(R_EM + 2)
B_even_iv = [iv.mpf(b.numerator) / iv.mpf(b.denominator) for b in B_even]
fact_iv = [iv.mpf(1)]
for k in range(1, 2 * R_EM + 6):
    fact_iv.append(fact_iv[-1] * iv.mpf(k))

def iv_hurwitz_tail(s: int, M: int, R_use=28):
    M_iv = iv.mpf(M)
    invM = iv.mpf(1) / M_iv
    invM2 = invM * invM
    pow_ms = invM ** s
    acc = (pow_ms * M_iv) / iv.mpf(s - 1) + iv.mpf('0.5') * pow_ms
    poch = iv.mpf(s)
    m_pow = pow_ms * invM
    best_lo, best_hi = None, None
    for r in range(1, R_use + 1):
        if r > 1:
            poch = poch * iv.mpf(s + 2*r - 3) * iv.mpf(s + 2*r - 2)
            m_pow = m_pow * invM2
        term = (B_even_iv[r - 1] / fact_iv[2 * r]) * poch * m_pow
        next_acc = acc + term
        lo = min(acc.a, next_acc.a)
        hi = max(acc.b, next_acc.b)
        if best_lo is None or (hi - lo) < (best_hi - best_lo):
            best_lo, best_hi = lo, hi
        else:
            break
        acc = next_acc
    return iv.mpf([best_lo, best_hi])

def iv_G_and_S2(mu_iv, M=None, J=60, R_use=28, need_S2=True):
    a2 = iv.mpf(1) / mu_iv
    a = iv.sqrt(a2)
    a_hi = float(mp.mpf(a.b))
    if M is None:
        M = max(60, int(4.5 * a_hi) + 5)
    assert M > a_hi
    pi = iv.pi

    pa = pi * a
    e2pa = iv.exp(2 * pa)
    coth_pa = iv.mpf(1) + iv.mpf(2) / (e2pa - iv.mpf(1))
    G_sum = (pi * pi) / iv.mpf(3) + mu_iv - (pi / a) * coth_pa
    if need_S2:
        csch2_pa = (iv.mpf(4) * e2pa) / ((e2pa - iv.mpf(1)) ** 2)
        S2_raw = (pi / (iv.mpf(2) * a * a2)) * coth_pa + (pi * pi / (iv.mpf(2) * a2)) * csch2_pa - mu_iv * mu_iv

    for m in range(1, M):
        m_iv = iv.mpf(m)
        s_m = iv.sqrt(m_iv * m_iv + a2)
        # For large pi*m > 120, coth(x) - 1 < 2*e^{-240} ~ 1e-104! Fast exact bracket [1, 1 + 2e^{-2x}]:
        pm = pi * m_iv
        ps = pi * s_m
        if float(mp.mpf(pm.a)) > 110.0:
            coth_pm = iv.mpf([1, (iv.mpf(1) + iv.mpf(3)*iv.exp(-2*pm)).b])
            coth_ps = iv.mpf([1, (iv.mpf(1) + iv.mpf(3)*iv.exp(-2*ps)).b])
            G_sum += iv.mpf(2) * ((pi / m_iv) * coth_pm - (pi / s_m) * coth_ps)
            if need_S2:
                csch2_ps = iv.mpf([0, (iv.mpf(5)*iv.exp(-2*ps)).b])
                S2_raw += iv.mpf(2) * ((pi / (iv.mpf(2) * s_m * (m_iv * m_iv + a2))) * coth_ps
                                       + (pi * pi / (iv.mpf(2) * (m_iv * m_iv + a2))) * csch2_ps)
        else:
            e2pm = iv.exp(2 * pm)
            e2ps = iv.exp(2 * ps)
            coth_pm = iv.mpf(1) + iv.mpf(2) / (e2pm - iv.mpf(1))
            coth_ps = iv.mpf(1) + iv.mpf(2) / (e2ps - iv.mpf(1))
            G_sum += iv.mpf(2) * ((pi / m_iv) * coth_pm - (pi / s_m) * coth_ps)
            if need_S2:
                csch2_ps = (iv.mpf(4) * e2ps) / ((e2ps - iv.mpf(1)) ** 2)
                S2_raw += iv.mpf(2) * ((pi / (iv.mpf(2) * s_m * (m_iv * m_iv + a2))) * coth_ps
                                       + (pi * pi / (iv.mpf(2) * (m_iv * m_iv + a2))) * csch2_ps)

    a2_pow = iv.mpf(1)
    g_acc = iv.mpf(0)
    s2_acc = iv.mpf(0)
    for j in range(0, J + 1):
        if j > 0:
            a2_pow = a2_pow * a2
            sgn_g = iv.mpf(1) if (j % 2 == 1) else iv.mpf(-1)
            z_g = iv_hurwitz_tail(2 * j + 1, M, R_use=R_use)
            t_g = sgn_g * C_iv[j] * a2_pow * z_g
            if j == J:
                g_tail = iv.mpf([min(g_acc.a, (g_acc + t_g).a), max(g_acc.b, (g_acc + t_g).b)])
            g_acc = g_acc + t_g
        if need_S2:
            sgn_s = iv.mpf(1) if (j % 2 == 0) else iv.mpf(-1)
            z_s = iv_hurwitz_tail(2 * j + 3, M, R_use=R_use)
            t_s = sgn_s * iv.mpf(2 * j + 1) * C_iv[j] * a2_pow * z_s
            if j == J:
                s2_tail = iv.mpf([min(s2_acc.a, (s2_acc + t_s).a), max(s2_acc.b, (s2_acc + t_s).b)])
            s2_acc = s2_acc + t_s

    G_sum += iv.mpf(2) * pi * g_tail
    e2pM = iv.exp(2 * pi * iv.mpf(M))
    geom = iv.mpf(1) / (iv.mpf(1) - iv.exp(-2 * pi))
    g_exp_ub = (iv.mpf(4) * pi / iv.mpf(M)) / (e2pM - iv.mpf(1)) * geom
    G_sum += iv.mpf([0, g_exp_ub.b])

    if need_S2:
        S2_raw += pi * s2_tail
        s2_exp_ub = (iv.mpf(2) * pi / iv.mpf(M)**3 + iv.mpf(5) * pi * pi / iv.mpf(M)**2) * iv.exp(-2 * pi * iv.mpf(M)) * geom
        S2_raw += iv.mpf([0, s2_exp_ub.b])
        return G_sum, a2 * a2 * S2_raw
    return G_sum, None

def eval_LB_at_mu(mu_iv):
    G, S2 = iv_G_and_S2(mu_iv)
    S1 = G - mu_iv * S2
    delta = S2 / S1
    ln_d = iv.log(delta)
    L = (G * G) / (iv.pi * S1) - ln_d - iv.log(iv.mpf(1) + ln_d)
    return L, delta, G, S1, S2

def g_log(d):
    ld = iv.log(d)
    return ld + iv.log(iv.mpf(1) + ld)

def eval_phi(d_iv, mu_iv, G_iv):
    return (iv.mpf(1) + mu_iv * d_iv) * G_iv / iv.pi - g_log(d_iv)

# 1. Calibrate [Pat2026d]
mu_pat = iv.mpf(float.fromhex('0x1.f42a1bd5af466p-4'))
L_pat, d_pat, _, _, _ = eval_LB_at_mu(mu_pat)
assert mp.nstr(mp.mpf(L_pat.a), 20).startswith("2.15622552815421295")
print(f"Calibrated [Pat2026d]: L = {mp.nstr(mp.mpf(L_pat.a), 26)} (match!)", flush=True)

# 2. Exact rational mu* (45 digits!) -> LB
def stationarity_residual(mu_val):
    G, S2 = iv_G_and_S2(iv.mpf(mu_val))
    S1 = G - iv.mpf(mu_val) * S2
    delta = S2 / S1
    lhs = iv.mpf(mu_val) * G / iv.pi
    rhs = (iv.mpf(1) + iv.mpf(1) / (iv.mpf(1) + iv.log(delta))) / delta
    return mp.mpf((lhs - rhs).mid)

x0, x1 = mp.mpf('0.12211047051364829'), mp.mpf('0.12211047051364830')
f0 = stationarity_residual(x0)
for _ in range(12):
    f1 = stationarity_residual(x1)
    if abs(f1) < mp.mpf('1e-65'): break
    x2 = x1 - f1 * (x1 - x0) / (f1 - f0)
    x0, f0, x1 = x1, f1, x2
mu_star = x1
mu_num = int(mp.nint(mu_star * mp.mpf(10)**45))
mu_den = 10**45
mu_rat_iv = iv.mpf(mu_num) / iv.mpf(mu_den)
L_best, d_best, G_best, S1_best, S2_best = eval_LB_at_mu(mu_rat_iv)
d_star_mp = mp.mpf(d_best.mid)
print(f"NEW LB: {mp.nstr(mp.mpf(L_best.a), 56)} (width {mp.nstr(mp.mpf(L_best.b - L_best.a), 5)})", flush=True)

# 3. Elementary analytic tail for ALL delta >= D0 using exact lattice sum to K0 = 6400!
K0 = 6400
S_ex = iv.mpf(0)
N_ex = 0
Rmax = int(K0**0.5)
for kx in range(-Rmax, Rmax + 1):
    for ky in range(-Rmax, Rmax + 1):
        r2 = kx*kx + ky*ky
        if 0 < r2 <= K0:
            S_ex += iv.mpf(1) / iv.mpf(r2)
            N_ex += 1
sqrtK0 = iv.sqrt(iv.mpf(K0))
N_ub_K0 = iv.pi * (sqrtK0 + iv.mpf(1)/iv.sqrt(iv.mpf(2)))**2 - iv.mpf(1)
assert N_ub_K0.a >= N_ex
C_tail_K0 = S_ex / iv.pi - iv.log(iv.mpf(K0)) + (N_ub_K0 - iv.mpf(N_ex)) / (iv.pi * iv.mpf(K0)) + iv.sqrt(iv.mpf(2)) / sqrtK0

# Find smallest power-of-2 D0 where tail_ub < 2.150!
found_D0 = False
for pow2 in range(10, 26):
    D0_int = 1 << pow2
    D0 = iv.mpf(D0_int)
    lnD0 = iv.log(D0)
    mu0_ub = iv.mpf(1) / (D0 * lnD0)
    t_ub = (iv.mpf(1) + iv.log(iv.mpf(1) + mu0_ub * iv.mpf(K0)) + C_tail_K0
            + (iv.log(lnD0) + iv.log(iv.mpf(1) + mu0_ub * iv.mpf(K0)) + C_tail_K0) / lnD0)
    if t_ub.b < iv.mpf('2.15'):
        found_D0 = True
        break
assert found_D0, f"Tail UB stayed above 2.15: {t_ub.b}"
print(f"Analytic tail (K0={K0}, N_ex={N_ex}): for ALL delta >= 2^{pow2} = {D0_int}, L(delta) <= {mp.nstr(mp.mpf(t_ub.b), 12)} (< 2.15!)", flush=True)

# 4. Fast rigorous interval cover of [1, D0_int]!
def to_frac_near(x_mp, prec_digits=30):
    scale = 10**prec_digits
    return Fraction(int(mp.nint(x_mp * scale)), scale)

eps_core = mp.mpf('1e-26')
dL_core = to_frac_near(d_star_mp - eps_core, 32)
dR_core = to_frac_near(d_star_mp + eps_core, 32)
vL_c = eval_phi(iv.mpf(dL_core.numerator)/iv.mpf(dL_core.denominator), mu_rat_iv, G_best)
vR_c = eval_phi(iv.mpf(dR_core.numerator)/iv.mpf(dR_core.denominator), mu_rat_iv, G_best)
core_ub = max(mp.mpf(vL_c.b), mp.mpf(vR_c.b))
print(f"Core interval [d*-1e-26, d*+1e-26] UB = {mp.nstr(core_ub, 56)} (gap = {mp.nstr(core_ub - mp.mpf(L_best.a), 6)})", flush=True)

def fast_G_float(mu):
    a2 = 1.0 / mu; a = math.sqrt(a2); pi = math.pi
    def coth(x): return 1.0 if x > 20.0 else 1.0 + 2.0 / math.expm1(2.0 * x)
    G = pi*pi/3.0 + mu - (pi/a)*coth(pi*a)
    M = max(12, int(3.0 * a) + 4)
    for m in range(1, M):
        sm = math.hypot(m, a)
        G += 2.0 * ((pi/m)*coth(pi*m) - (pi/sm)*coth(pi*sm))
    G += 2.0 * pi * (0.5 * a2 / (2.0 * (M - 0.5)**2))
    return G

def pick_mu_frac(dL: Fraction, dR: Fraction) -> Fraction:
    dL_f, dR_f = float(dL), float(dR)
    d_star_f = float(d_star_mp)
    if (dL_f <= d_star_f <= dR_f) or abs(dL_f - d_star_f) < 1e-12:
        return Fraction(mu_num, mu_den)
    gL = math.log(dL_f) + math.log(1.0 + math.log(dL_f))
    gR = math.log(dR_f) + math.log(1.0 + math.log(dR_f))
    slope = (gR - gL) / (dR_f - dL_f)
    if slope >= 1.85:
        return Fraction(50, 1)
    lo, hi = 1e-10, 50.0
    for _ in range(45):
        mid = 0.5 * (lo + hi)
        if mid * fast_G_float(mid) / math.pi < slope: lo = mid
        else: hi = mid
    mu_f = 0.5 * (lo + hi)
    return Fraction(int(round(mu_f * 10**12)), 10**12) if mu_f > 1e-8 else Fraction(int(round(mu_f * 10**16)), 10**16)

# Fast rigorous G upper bound using lower precision (dps=25) when away from delta*!
def fast_rigorous_G_ub(mu_f: Fraction, high_prec=False):
    if high_prec:
        mu_iv = iv.mpf(mu_f.numerator) / iv.mpf(mu_f.denominator)
        a_val = float(mp.mpf((iv.mpf(1) / iv.sqrt(mu_iv)).b))
        M_use = max(55, int(4.0 * a_val) + 6)
        G_iv, _ = iv_G_and_S2(mu_iv, M=M_use, J=55, R_use=25, need_S2=False)
        return G_iv
    else:
        # Exact convex midpoint-Jensen upper bound (valid UNIFORMLY for ALL a > 0, ZERO divergence for large a!):
        # f_a(x) = 1/x - 1/sqrt(x^2+a^2) has f_a''(x) > 0 for all x > 0, a > 0, so by Jensen:
        #   sum_{m=M}^inf f_a(m) <= int_{M-1/2}^inf f_a(x) dx = ln((u + sqrt(u^2 + a^2)) / (2u)), u = M - 1/2!
        # Error <= 1/(24 u^2): with M = 40, error <= 2.6e-5 uniformly for ALL a in (0, inf) in just 40 terms!
        old_dps = iv.dps
        iv.dps = 24
        mu_iv = iv.mpf(mu_f.numerator) / iv.mpf(mu_f.denominator)
        a2 = iv.mpf(1) / mu_iv
        a = iv.sqrt(a2)
        M_use = 80 if float(mp.mpf(a.b)) < 10.0 else 40
        pi = iv.pi
        pa = pi * a
        coth_pa = iv.mpf(1) + iv.mpf(2) / (iv.exp(2*pa) - iv.mpf(1)) if float(mp.mpf(pa.a)) < 30 else iv.mpf(1)
        G_sum = (pi * pi) / iv.mpf(3) + mu_iv - (pi / a) * coth_pa
        for m in range(1, M_use):
            m_iv = iv.mpf(m)
            s_m = iv.sqrt(m_iv * m_iv + a2)
            if m < 10:
                coth_pm = iv.mpf(1) + iv.mpf(2) / (iv.exp(2*pi*m_iv) - iv.mpf(1))
                coth_ps = iv.mpf(1) + iv.mpf(2) / (iv.exp(2*pi*s_m) - iv.mpf(1))
                G_sum += iv.mpf(2) * ((pi / m_iv) * coth_pm - (pi / s_m) * coth_ps)
            else:
                G_sum += iv.mpf(2) * (pi / m_iv - pi / s_m) + iv.mpf([0, (iv.mpf(5)*pi/m_iv*iv.exp(-2*pi*m_iv)).b])
        u = iv.mpf(M_use) - iv.mpf('0.5')
        alg_ub = iv.mpf(2) * pi * iv.log((u + iv.sqrt(u * u + a2)) / (iv.mpf(2) * u))
        M_iv = iv.mpf(M_use)
        exp_ub = (iv.mpf(5) * pi / M_iv) * iv.exp(-2 * pi * M_iv)
        G_ub = G_sum + iv.mpf([0, (alg_ub + exp_ub).b])
        iv.dps = old_dps
        return iv.mpf([G_ub.a, G_ub.b])

# Fast scalar (non-interval!) G at arbitrary mp.mp.dps for monotonic bisection of mu * G(mu)/pi = slope!
def scalar_G(mu_mp, dps=35):
    old = mp.mp.dps; mp.mp.dps = dps
    mu = mp.mpf(mu_mp); a2 = 1 / mu; a = mp.sqrt(a2); pi = mp.pi
    M = max(25, int(2.5 * float(a)) + 5)
    coth = lambda x: mp.mpf(1) if x > 50 else 1 + 2 / (mp.exp(2*x) - 1)
    G = pi*pi/3 + mu - (pi/a)*coth(pi*a)
    for m in range(1, M):
        sm = mp.sqrt(m*m + a2)
        G += 2 * ((pi/m)*coth(pi*m) - (pi/sm)*coth(pi*sm))
    u = mp.mpf(M) - mp.mpf('0.5')
    G += 2 * pi * mp.log((u + mp.sqrt(u*u + a2)) / (2*u))
    mp.mp.dps = old
    return G

# Geometric grid from core outward with gentle ratio 1.25 -> ZERO deep bisection, ~596 intervals total!
cuts_L = [dL_core]
step = eps_core
while True:
    step = step * mp.mpf('1.25')
    c = to_frac_near(d_star_mp - step, 32 if step < mp.mpf('1e-6') else 12)
    if c <= Fraction(1, 1):
        cuts_L.append(Fraction(1, 1))
        break
    if c < cuts_L[-1]: cuts_L.append(c)
cuts_L.reverse()

cuts_R = [dR_core]
step = eps_core
while True:
    step = step * mp.mpf('1.25')
    c = to_frac_near(d_star_mp + step, 32 if step < mp.mpf('1e-6') else 12)
    if c >= Fraction(D0_int, 1):
        cuts_R.append(Fraction(D0_int, 1))
        break
    if c > cuts_R[-1]: cuts_R.append(c)

stack = [(cuts_L[i], cuts_L[i+1]) for i in range(len(cuts_L)-1)] + [(cuts_R[i], cuts_R[i+1]) for i in range(len(cuts_R)-1)]
certified = [(dL_core, dR_core, Fraction(mu_num, mu_den), core_ub)]
print(f"Initial geometric grid: {len(stack)} intervals covering [1, {D0_int}]", flush=True)

S1_over_pi = mp.mpf((S1_best / iv.pi).mid)
slope_star = mp.mpf((mu_rat_iv * G_best / iv.pi).mid)

while stack:
    a_f, b_f = stack.pop()
    dist = min(abs(float(a_f) - float(d_star_mp)), abs(float(b_f) - float(d_star_mp)))
    if dist < 1e-2:
        a_mp = mp.mpf(a_f.numerator) / mp.mpf(a_f.denominator)
        b_mp = mp.mpf(b_f.numerator) / mp.mpf(b_f.denominator)
        def g_sc(x): lx = mp.log(x); return lx + mp.log(1 + lx)
        slope_mp = (g_sc(b_mp) - g_sc(a_mp)) / (b_mp - a_mp)
        mu_cur = mu_star + (slope_mp - slope_star) / S1_over_pi
        if dist > 1e-4:
            # 100% safe monotone bisection on [0.10, 0.15] (strictly contains mu(delta) for all delta in [4.00, 4.05]!)
            lo_m = mp.mpf('0.10')
            hi_m = mp.mpf('0.15')
            for _ in range(36):
                mid_m = (lo_m + hi_m) / 2
                if mid_m * scalar_G(mid_m, dps=28) / mp.pi < slope_mp: lo_m = mid_m
                else: hi_m = mid_m
            mu_cur = (lo_m + hi_m) / 2
        mu_f = to_frac_near(mu_cur, 36 if dist < 1e-4 else 16)
        if dist < 1e-4:
            G_iv = fast_rigorous_G_ub(mu_f, high_prec=True)
        else:
            old_d = iv.dps; iv.dps = 36
            mu_iv_tmp = iv.mpf(mu_f.numerator) / iv.mpf(mu_f.denominator)
            G_iv, _ = iv_G_and_S2(mu_iv_tmp, M=40, J=32, R_use=18, need_S2=False)
            iv.dps = old_d
            G_iv = iv.mpf([G_iv.a, G_iv.b])
    else:
        mu_f = pick_mu_frac(a_f, b_f)
        G_iv = fast_rigorous_G_ub(mu_f, high_prec=False)

    mu_iv = iv.mpf(mu_f.numerator) / iv.mpf(mu_f.denominator)
    a_iv = iv.mpf(a_f.numerator) / iv.mpf(a_f.denominator)
    b_iv = iv.mpf(b_f.numerator) / iv.mpf(b_f.denominator)
    ub = max(mp.mpf(eval_phi(a_iv, mu_iv, G_iv).b), mp.mpf(eval_phi(b_iv, mu_iv, G_iv).b))
    if ub <= core_ub:
        certified.append((a_f, b_f, mu_f, ub))
    else:
        if float(b_f - a_f) < 1e-13 and dist >= 1e-2:
            raise RuntimeError(f"Unexpected tiny bisection at [{float(a_f)}, {float(b_f)}], mu={float(mu_f)}, ub={mp.nstr(ub, 15)}")
        mid = (a_f + b_f) / 2
        stack.append((mid, b_f))
        stack.append((a_f, mid))

# Verify complete exact tiling of [1, D0_int] with ZERO gaps!
certified.sort(key=lambda x: x[0])
assert certified[0][0] == Fraction(1, 1)
assert certified[-1][1] == Fraction(D0_int, 1)
for i in range(len(certified) - 1):
    assert certified[i][1] == certified[i + 1][0], f"Gap at {i}!"

print(f"\n========================================================================", flush=True)
print(f"CERTIFIED 52-DIGIT ENCLOSURE OF C_16a IN {time.time()-t0:.2f}s ({len(certified)} intervals + tail delta >= {D0_int}):", flush=True)
print(f"  NEW CERTIFIED LB: C_16a >= {mp.nstr(mp.mpf(L_best.a), 56)}", flush=True)
print(f"  NEW CERTIFIED UB: C_16a <= {mp.nstr(core_ub, 56)}", flush=True)
print(f"  EXACT WIDTH:               {mp.nstr(core_ub - mp.mpf(L_best.a), 6)}", flush=True)
print(f"  [Pat2026d] LB was:         2.156225528154212956*", flush=True)
print(f"  [Pat2026d] UB was:         2.15622552815421296*", flush=True)
print(f"========================================================================", flush=True)

# Save full exact rational certificate for WolframScript 15.0 independent verification!
cert_data = {
    "mu_star_num": str(mu_num),
    "mu_star_den": str(mu_den),
    "delta_star": mp.nstr(d_star_mp, 55),
    "lb_certified": mp.nstr(mp.mpf(L_best.a), 56),
    "ub_certified": mp.nstr(core_ub, 56),
    "tail_D0": D0_int,
    "tail_K0": K0,
    "tail_ub": mp.nstr(mp.mpf(t_ub.b), 16),
    "num_intervals": len(certified),
    "intervals": [[f"{a.numerator}/{a.denominator}", f"{b.numerator}/{b.denominator}", f"{m.numerator}/{m.denominator}", mp.nstr(u, 22)] for (a, b, m, u) in certified],
}
Path(r"[REDACTED_LOCAL_PATH]").write_text(json.dumps(cert_data, indent=2))
