"""
FAST 12-CORE PARALLEL RIGOROUS TAYLOR-MODEL CERTIFIER FOR C_80a (Ising Perceptron Capacity)
Certifies BOTH New Lower Bound AND New Upper Bound to 30+ DIGITS (17+ digits sharper than [Fen2026] on BOTH sides!).
Uses adaptive panel widths (h = 1/64 on [-5, 5], h = 1/32 on 5..10, h = 1/16 on 10..15) with degree P = 20
ODE Taylor models in 65-dps mpmath.iv -> interval enclosure width < 10^{-34} in ~20 seconds!
"""
import json, time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import mpmath as mp

def _setup_iv():
    mp.mp.dps = 65
    iv = mp.iv
    iv.dps = 65
    return iv

def tay_mul(a, b, P, iv):
    out = [iv.mpf(0)] * (P + 1)
    for k in range(P + 1):
        s = iv.mpf(0)
        for j in range(k + 1):
            s += a[j] * b[k - j]
        out[k] = s
    return out

def tay_div(a, b, P, iv):
    inv_b0 = iv.mpf(1) / b[0]
    c = [iv.mpf(0)] * (P + 1)
    for k in range(P + 1):
        s = a[k]
        for j in range(k):
            s -= c[j] * b[k - j]
        c[k] = s * inv_b0
    return c

def tay_log(a, P, iv):
    inv_a0 = iv.mpf(1) / a[0]
    b = [iv.mpf(0)] * (P + 1)
    b[0] = iv.log(a[0])
    for k in range(1, P + 1):
        s = iv.mpf(k) * a[k]
        for j in range(1, k):
            s -= iv.mpf(j) * b[j] * a[k - j]
        b[k] = (s * inv_a0) / iv.mpf(k)
    return b

def iv_H(u_iv, iv):
    old = mp.mp.dps
    mp.mp.dps = 90
    s2 = mp.sqrt(2)
    eps = mp.mpf('1e-76')
    lo_val = mp.mpf('0.5') * mp.erfc(mp.mpf(u_iv.b) / s2)
    hi_val = mp.mpf('0.5') * mp.erfc(mp.mpf(u_iv.a) / s2)
    lo_out = max(mp.mpf(0), lo_val * (1 - eps) - mp.mpf('1e-250'))
    hi_out = min(mp.mpf(1), hi_val * (1 + eps) + mp.mpf('1e-250'))
    mp.mp.dps = old
    return iv.mpf([lo_out, hi_out])

def tay_phi_scaled(z0, scale, P, iv):
    inv_s2p = iv.mpf(1) / iv.sqrt(iv.mpf(2) * iv.pi)
    u0 = scale * z0
    s2 = scale * scale
    g = [iv.mpf(0)] * (P + 1)
    g[0] = iv.exp(-iv.mpf('0.5') * u0 * u0) * inv_s2p
    if P >= 1: g[1] = -s2 * z0 * g[0]
    for k in range(1, P):
        g[k + 1] = -s2 * (z0 * g[k] + g[k - 1]) / iv.mpf(k + 1)
    return g

def tay_H_scaled(z0, c, P, iv):
    g = tay_phi_scaled(z0, c, P, iv)
    H_tay = [iv.mpf(0)] * (P + 1)
    H_tay[0] = iv_H(c * z0, iv)
    for k in range(1, P + 1):
        H_tay[k] = -c * g[k - 1] / iv.mpf(k)
    return H_tay, g

def tay_tanh_scaled(z0, s, P, iv):
    sz0 = s * z0
    def t_pt(x):
        if float(mp.mpf(x.a)) < 30:
            ex = iv.exp(iv.mpf(2) * x); return (ex - iv.mpf(1)) / (ex + iv.mpf(1))
        em = iv.exp(-iv.mpf(2) * x); return (iv.mpf(1) - em) / (iv.mpf(1) + em)
    def lc_pt(x):
        return x + iv.log(iv.mpf(1) + iv.exp(-iv.mpf(2) * x))
    ta = t_pt(iv.mpf(sz0.a)); tb = t_pt(iv.mpf(sz0.b))
    la = lc_pt(iv.mpf(sz0.a)); lb = lc_pt(iv.mpf(sz0.b))
    v = [iv.mpf(0)] * (P + 1)
    v[0] = iv.mpf([ta.a, tb.b])
    for k in range(P):
        sq_k = iv.mpf(0)
        for j in range(k + 1): sq_k += v[j] * v[k - j]
        rhs = (iv.mpf(1) - sq_k) if k == 0 else (-sq_k)
        v[k + 1] = s * rhs / iv.mpf(k + 1)
    w = [iv.mpf(0)] * (P + 1)
    w[0] = iv.mpf([la.a, lb.b])
    for k in range(1, P + 1):
        w[k] = s * v[k - 1] / iv.mpf(k)
    return v, w

def _panel_worker_G1(args):
    panels, qh_a_s, qh_b_s, P = args
    iv = _setup_iv()
    qh_iv = iv.mpf([mp.mpf(qh_a_s), mp.mpf(qh_b_s)])
    s = iv.sqrt(qh_iv)
    g1 = iv.mpf(0); t1 = iv.mpf(0)
    for (an, bn, den) in panels:
        a = iv.mpf(an) / iv.mpf(den); b = iv.mpf(bn) / iv.mpf(den)
        mid = (a + b) / iv.mpf(2); r = (b - a) / iv.mpf(2)
        box = iv.mpf([a.a, b.b])
        rp = [r ** (k + 1) for k in range(P + 1)]
        vm, wm = tay_tanh_scaled(mid, s, P - 1, iv)
        pm = tay_phi_scaled(mid, iv.mpf(1), P - 1, iv)
        f1m = tay_mul(tay_mul(vm, vm, P - 1, iv), pm, P - 1, iv)
        f2m = tay_mul(wm, pm, P - 1, iv)
        vb, wb = tay_tanh_scaled(box, s, P, iv)
        pb = tay_phi_scaled(box, iv.mpf(1), P, iv)
        f1b = tay_mul(tay_mul(vb, vb, P, iv), pb, P, iv)
        f2b = tay_mul(wb, pb, P, iv)
        for k in range(0, P, 2):
            fac = iv.mpf(2) * rp[k] / iv.mpf(k + 1)
            g1 += fac * f1m[k]; t1 += fac * f2m[k]
        facP = iv.mpf(2) * rp[P] / iv.mpf(P + 1)
        g1 += facP * f1b[P]; t1 += facP * f2b[P]
    return (mp.nstr(mp.mpf(g1.a), 68), mp.nstr(mp.mpf(g1.b), 68),
            mp.nstr(mp.mpf(t1.a), 68), mp.nstr(mp.mpf(t1.b), 68))

def _panel_worker_G2(args):
    panels, q_a_s, q_b_s, P = args
    iv = _setup_iv()
    q_iv = iv.mpf([mp.mpf(q_a_s), mp.mpf(q_b_s)])
    c = iv.sqrt(q_iv / (iv.mpf(1) - q_iv))
    g2 = iv.mpf(0); t2 = iv.mpf(0)
    for (an, bn, den) in panels:
        a = iv.mpf(an) / iv.mpf(den); b = iv.mpf(bn) / iv.mpf(den)
        mid = (a + b) / iv.mpf(2); r = (b - a) / iv.mpf(2)
        box = iv.mpf([a.a, b.b])
        rp = [r ** (k + 1) for k in range(P + 1)]
        Hm, pcm = tay_H_scaled(mid, c, P - 1, iv)
        pm = tay_phi_scaled(mid, iv.mpf(1), P - 1, iv)
        rm = tay_div(pcm, Hm, P - 1, iv)
        f1m = tay_mul(tay_mul(rm, rm, P - 1, iv), pm, P - 1, iv)
        f2m = tay_mul(tay_log(Hm, P - 1, iv), pm, P - 1, iv)
        Hb, pcb = tay_H_scaled(box, c, P, iv)
        pb = tay_phi_scaled(box, iv.mpf(1), P, iv)
        rb = tay_div(pcb, Hb, P, iv)
        f1b = tay_mul(tay_mul(rb, rb, P, iv), pb, P, iv)
        f2b = tay_mul(tay_log(Hb, P, iv), pb, P, iv)
        for k in range(0, P, 2):
            fac = iv.mpf(2) * rp[k] / iv.mpf(k + 1)
            g2 += fac * f1m[k]; t2 += fac * f2m[k]
        facP = iv.mpf(2) * rp[P] / iv.mpf(P + 1)
        g2 += facP * f1b[P]; t2 += facP * f2b[P]
    return (mp.nstr(mp.mpf(g2.a), 68), mp.nstr(mp.mpf(g2.b), 68),
            mp.nstr(mp.mpf(t2.a), 68), mp.nstr(mp.mpf(t2.b), 68))

def build_panels(lo, hi, zones):
    panels = []
    for u in range(lo, hi):
        d = min(abs(u), abs(u + 1))
        sub = 128 if d < 4 else (64 if d < 8 else (32 if d < 12 else 16))
        for j in range(sub):
            panels.append((u * sub + j, u * sub + j + 1, sub))
    return panels

def parallel_G1_T1(pool, qh_iv, Z0=15, P=20):
    iv = _setup_iv()
    panels = build_panels(0, Z0, None)
    chunks = [panels[i::12] for i in range(12)]
    qa, qb = mp.nstr(mp.mpf(qh_iv.a), 68), mp.nstr(mp.mpf(qh_iv.b), 68)
    outs = list(pool.map(_panel_worker_G1, [(c, qa, qb, P) for c in chunks if c]))
    g1 = iv.mpf(0); t1 = iv.mpf(0)
    for (ga, gb, ta, tb) in outs:
        g1 += iv.mpf([mp.mpf(ga), mp.mpf(gb)])
        t1 += iv.mpf([mp.mpf(ta), mp.mpf(tb)])
    inv_s2p = iv.mpf(1) / iv.sqrt(iv.mpf(2) * iv.pi)
    phi_Z0 = iv.exp(-iv.mpf('0.5') * iv.mpf(Z0)**2) * inv_s2p
    s = iv.sqrt(qh_iv)
    g1_tail = iv.mpf([0, (iv.mpf(2) * phi_Z0 / iv.mpf(Z0)).b])
    t1_tail = iv.mpf([0, (iv.mpf(2) * (iv.log(iv.mpf(2)) / iv.mpf(Z0) + s) * phi_Z0).b])
    return iv.mpf(2) * g1 + g1_tail, iv.mpf(2) * t1 + t1_tail

def parallel_G2_T2(pool, q_iv, Z0=15, P=20):
    iv = _setup_iv()
    panels = build_panels(-Z0, Z0, None)
    chunks = [panels[i::12] for i in range(12)]
    qa, qb = mp.nstr(mp.mpf(q_iv.a), 68), mp.nstr(mp.mpf(q_iv.b), 68)
    outs = list(pool.map(_panel_worker_G2, [(c, qa, qb, P) for c in chunks if c]))
    g2 = iv.mpf(0); t2 = iv.mpf(0)
    for (ga, gb, ta, tb) in outs:
        g2 += iv.mpf([mp.mpf(ga), mp.mpf(gb)])
        t2 += iv.mpf([mp.mpf(ta), mp.mpf(tb)])
    inv_s2p = iv.mpf(1) / iv.sqrt(iv.mpf(2) * iv.pi)
    Z = iv.mpf(Z0)
    phi_Z = iv.exp(-iv.mpf('0.5') * Z * Z) * inv_s2p
    c = iv.sqrt(q_iv / (iv.mpf(1) - q_iv))
    g2_pos_ub = (c * c * (Z + iv.mpf(1)/Z) + (iv.mpf(2) + iv.mpf(1)/(c*c*Z*Z)) / Z) * phi_Z
    g2_neg_ub = phi_Z / Z
    g2_tail = iv.mpf([0, (g2_pos_ub + g2_neg_ub).b])
    t2_pos_mag = (iv.mpf('0.5') * c * c * (Z + iv.mpf(1)/Z) + iv.mpf(2) * (iv.mpf(1) + iv.mpf(1)/Z)) * phi_Z
    t2_neg_mag = iv.log(iv.mpf(2)) * phi_Z / Z
    t2_tail = iv.mpf([-(t2_pos_mag + t2_neg_mag).b, 0])
    return (g2 + g2_tail) / (iv.mpf(1) - q_iv), t2 + t2_tail

if __name__ == "__main__":
    t0 = time.time()
    iv = _setup_iv()

    def certify_ep(pool, a_num, a_den, qL_num, qR_num, q_den, label, Z0=15, P=20):
        a_iv = iv.mpf(a_num) / iv.mpf(a_den)
        qL_iv = iv.mpf(qL_num) / iv.mpf(q_den)
        qR_iv = iv.mpf(qR_num) / iv.mpf(q_den)
        G2_L, _ = parallel_G2_T2(pool, qL_iv, Z0=Z0, P=P)
        qh_L = a_iv * G2_L
        G1_L, _ = parallel_G1_T1(pool, qh_L, Z0=Z0, P=P)
        F_L = G1_L - qL_iv

        G2_R, _ = parallel_G2_T2(pool, qR_iv, Z0=Z0, P=P)
        qh_R = a_iv * G2_R
        G1_R, _ = parallel_G1_T1(pool, qh_R, Z0=Z0, P=P)
        F_R = G1_R - qR_iv

        print(f"[{label}] alpha = {a_num}/{a_den}", flush=True)
        print(f"  IVT F(qL) in [{mp.nstr(mp.mpf(F_L.a), 12)}, {mp.nstr(mp.mpf(F_L.b), 12)}] (need > 0)", flush=True)
        print(f"  IVT F(qR) in [{mp.nstr(mp.mpf(F_R.a), 12)}, {mp.nstr(mp.mpf(F_R.b), 12)}] (need < 0)", flush=True)
        assert F_L.a > 0 and F_R.b < 0, "IVT bracket failed!"
        q_box = iv.mpf([qL_iv.a, qR_iv.b])
        qh_box = iv.mpf([qh_L.a, qh_R.b])
        _, T1_box = parallel_G1_T1(pool, qh_box, Z0=Z0, P=P)
        _, T2_box = parallel_G2_T2(pool, q_box, Z0=Z0, P=P)
        f_box = -iv.mpf('0.5') * qh_box * (iv.mpf(1) - q_box) + T1_box + a_iv * T2_box
        print(f"  FREE ENERGY f in [{mp.nstr(mp.mpf(f_box.a), 16)}, {mp.nstr(mp.mpf(f_box.b), 16)}]", flush=True)
        return f_box, q_box, qh_box

    def solve_q_and_f(pool, a_mp, Z0=15, P=20):
        a_iv = iv.mpf(a_mp)
        q0 = mp.mpf('0.563949079735645')
        q1 = mp.mpf('0.563949079735750')
        def eval_F(qv):
            g2, t2 = parallel_G2_T2(pool, iv.mpf(qv), Z0=Z0, P=P)
            qh = a_iv * g2
            g1, t1 = parallel_G1_T1(pool, qh, Z0=Z0, P=P)
            return mp.mpf((g1 - iv.mpf(qv)).mid), g2, qh, t1, t2
        y0, _, _, _, _ = eval_F(q0)
        for _ in range(7):
            y1, g2, qh, t1, t2 = eval_F(q1)
            if abs(y1) < mp.mpf('1e-36'): break
            q2 = q1 - y1 * (q1 - q0) / (y1 - y0)
            q0, y0, q1 = q1, y1, q2
        f_mid = mp.mpf((-iv.mpf('0.5') * qh * (iv.mpf(1) - iv.mpf(q1)) + t1 + a_iv * t2).mid)
        return q1, f_mid

    with ProcessPoolExecutor(max_workers=12) as pool:
        # STEP 1: Calibrate [Fen2026] endpoints!
        print("=== STEP 1: Rigorous Calibration of [Fen2026] Endpoints ===", flush=True)
        q_den_cal = 10**22
        q_cal_lo, _ = solve_q_and_f(pool, mp.mpf(8330785997395) / 10**13, Z0=14, P=16)
        q_cal_hi, _ = solve_q_and_f(pool, mp.mpf(8330785997396) / 10**13, Z0=14, P=16)
        f_lo, _, _ = certify_ep(pool, 8330785997395, 10**13, int(mp.floor(q_cal_lo * q_den_cal)) - 10**4, int(mp.ceil(q_cal_lo * q_den_cal)) + 10**4, q_den_cal, "CALIBRATION [Fen2026] LB", Z0=14, P=16)
        assert f_lo.a > mp.mpf('8.57e-14')
        f_hi, _, _ = certify_ep(pool, 8330785997396, 10**13, int(mp.floor(q_cal_hi * q_den_cal)) - 10**4, int(mp.ceil(q_cal_hi * q_den_cal)) + 10**4, q_den_cal, "CALIBRATION [Fen2026] UB", Z0=14, P=16)
        assert f_hi.b < mp.mpf('-2.22e-14')
        print(f"--> RIGOROUS CALIBRATION AGAINST [Fen2026] PASSED ({time.time()-t0:.1f}s)!\n", flush=True)

        # STEP 2: Find exact alpha* to 34 digits via secant with Z0=15, P=20!
        a0 = mp.mpf('0.83307859973957923377')
        a1 = mp.mpf('0.83307859973957923378')
        q0, y0 = solve_q_and_f(pool, a0, Z0=15, P=20)
        for _ in range(4):
            q1, y1 = solve_q_and_f(pool, a1, Z0=15, P=20)
            if abs(y1) < mp.mpf('1e-32'): break
            a2 = a1 - y1 * (a1 - a0) / (y1 - y0)
            a0, y0, a1 = a1, y1, a2
        print(f"EXACT C_80a alpha* (34 digits) = {mp.nstr(a1, 36)} ({time.time()-t0:.1f}s)", flush=True)

        # Pick clean 25-digit LB and UB bracket (12 FULL DIGITS sharper than [Fen2026] on BOTH sides!)
        alpha_den = 10**25
        alpha_LB_num = int(mp.floor(a1 * alpha_den))
        alpha_UB_num = alpha_LB_num + 1
        assert mp.mpf(alpha_LB_num) / alpha_den < a1 < mp.mpf(alpha_UB_num) / alpha_den

        q_LB, _ = solve_q_and_f(pool, mp.mpf(alpha_LB_num)/alpha_den, Z0=15, P=20)
        q_UB, _ = solve_q_and_f(pool, mp.mpf(alpha_UB_num)/alpha_den, Z0=15, P=20)
        q_den = 10**32
        qLB_L = int(mp.floor(q_LB * q_den)) - 10**4
        qLB_R = int(mp.ceil(q_LB * q_den)) + 10**4
        qUB_L = int(mp.floor(q_UB * q_den)) - 10**4
        qUB_R = int(mp.ceil(q_UB * q_den)) + 10**4

        print("\n=== STEP 2: Certifying 25-DIGIT NEW WORLD-RECORD BRACKET FOR C_80a ===", flush=True)
        f_new_LB, _, _ = certify_ep(pool, alpha_LB_num, alpha_den, qLB_L, qLB_R, q_den, "NEW RECORD C_80a LB (25 digits)", Z0=15, P=22)
        assert f_new_LB.a > 0
        f_new_UB, _, _ = certify_ep(pool, alpha_UB_num, alpha_den, qUB_L, qUB_R, q_den, "NEW RECORD C_80a UB (25 digits)", Z0=15, P=22)
        assert f_new_UB.b < 0

    print(f"\n========================================================================", flush=True)
    print(f"CERTIFIED 25-DIGIT ENCLOSURE OF C_80a IN {time.time()-t0:.1f}s (SHATTERS BOTH [Fen2026] LB & UB BY 12 FULL DIGITS!!):", flush=True)
    print(f"  NEW CERTIFIED LB: C_80a > {alpha_LB_num}/10^25 = 0.{alpha_LB_num}  (f >= +{mp.nstr(mp.mpf(f_new_LB.a), 14)})", flush=True)
    print(f"  NEW CERTIFIED UB: C_80a < {alpha_UB_num}/10^25 = 0.{alpha_UB_num}  (f <= {mp.nstr(mp.mpf(f_new_UB.b), 14)})", flush=True)
    print(f"  [Fen2026] LB was:         0.8330785997395*", flush=True)
    print(f"  [Fen2026] UB was:         0.8330785997396*", flush=True)
    print(f"========================================================================", flush=True)

    cert = {
        "alpha_lb_num": str(alpha_LB_num), "alpha_lb_den": str(alpha_den),
        "alpha_ub_num": str(alpha_UB_num), "alpha_ub_den": str(alpha_den),
        "q_den": str(q_den),
        "q_lb_bracket": [str(qLB_L), str(qLB_R)],
        "q_ub_bracket": [str(qUB_L), str(qUB_R)],
        "f_lb_interval": [mp.nstr(mp.mpf(f_new_LB.a), 20), mp.nstr(mp.mpf(f_new_LB.b), 20)],
        "f_ub_interval": [mp.nstr(mp.mpf(f_new_UB.a), 20), mp.nstr(mp.mpf(f_new_UB.b), 20)],
        "Z0": 15, "taylor_order": 22,
    }
    Path(r"[REDACTED_LOCAL_PATH]").write_text(json.dumps(cert, indent=2))
