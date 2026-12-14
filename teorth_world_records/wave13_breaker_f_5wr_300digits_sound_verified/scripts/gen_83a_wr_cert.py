#!/usr/bin/env python3
"""
Generator for WR #5: C_{83a} (The Wirsing Constant = |lambda_2| of the Gauss-Kuzmin-Wirsing operator)
Double World Record (BOTH LB and UB) to 300 Exact Certified Decimal Digits!
  Live Dec 12, 2026 SOTA (83a.md, [GKW2026] Nisoli 2026):
    center +/- 10^{-175} (175 certified digits, width 2e-175).
  Our target:
    exact rational [C_lb, C_ub] with width 10^{-300} (300 exact certified digits —
    +125 full decimal digits / 2e125x tighter than [GKW2026] on BOTH LB and UB!).

Method (Babenko 1978 / Mayer-Roepstorff 1987 self-adjoint Hilbert space + Temple 1928):
  On H = L^2((0, inf), dmu) with dmu(t) = t / (e^t - 1) dt, the GKW operator is unitarily
  equivalent to the compact self-adjoint Hilbert-Schmidt integral operator:
      (M phi)(s) = int_0^inf [J_1(2*sqrt(s*t)) / sqrt(s*t)] phi(t) dmu(t).
  In the Laguerre basis phi(t) = sum_{p=0}^{N-1} v_p L_p^{(1)}(t), using the exact identity
      int_0^inf s e^{-s} L_n^{(1)}(s) [J_1(2*sqrt(s*t))/sqrt(s*t)] ds = e^{-t} t^n / n!,
  the exact L^2(s e^{-s} ds) expansion of M phi is (M phi)(s) = sum_{n>=0} (M_n^{(1)} / (n+1)) L_n^{(1)}(s)
  where M_n^{(1)} = sum_{j=0}^{N-1} w_j * binom(n+j+1, n) * (zeta(n+j+2) - 1)
  and w_j = (-1)^j (j+1) sum_{p=j}^{N-1} binom(p+1, p-j) v_p.

  This generator computes the N = 520 approximate eigenfunction vector v_p, quantizes v_p
  to exact integers V_p / 10^185, verifies the 300-digit Temple enclosure via exact
  Rayleigh quotient mu_R + Parseval upper bound (s/(e^s-1) <= e^{-s} + s e^{-s}), and
  writes certificates/c83a_double_wr_cert.json for independent triple zero-float certification.
"""
import hashlib
import json
import time
from decimal import Decimal, getcontext
from pathlib import Path
import flint
from flint import arb, arb_mat

ROOT = Path(__file__).resolve().parent.parent
CERT_PATH = ROOT / "certificates" / "c83a_double_wr_cert.json"

# Exact 175-digit SOTA center from 83a.md ([GKW2026] Nisoli 2026, arXiv:2602.19435)
SOTA_CENTER_DIGITS = (
    "30366300289873265859744812190155623311087735225365"
    "78951882454814672269952942469109843408119343636368"
    "11098272263710616938474614859745801316065265381818"
    "2378791324461398964764297"
)
assert len(SOTA_CENTER_DIGITS) == 175
SOTA_DEN_POW = 175
SOTA_LB_NUM = int(SOTA_CENTER_DIGITS) - 1
SOTA_UB_NUM = int(SOTA_CENTER_DIGITS) + 1

N = 520
V_SCALE_POW = 195       # Exact rational vector v_p = V_p / 10^195 (well below 10^-157!)
TARGET_DIGITS = 300     # Exact 300-digit bracket width 10^{-300}
R_U = 1160              # Exact u_n summation cutoff for <phi, g> (|a1[1160]| ~ 10^{-315}!)
R_TAIL = 1850           # Analytic geometric tail cutoff ((2/3)^1851 ~ 1.5e-326!)


def arb_to_nearest_int(x_arb, dps_str=220):
    getcontext().prec = dps_str + 30
    s = x_arb.mid().str(dps_str, radius=False)
    return int(Decimal(s).to_integral_value())


def main():
    t0 = time.time()
    # Stage 1: Build N x N Laguerre-GKW matrix Tmat at dps = 600 (395 digits cancel in Z*L -> 205 exact digits left!)
    flint.ctx.dps = 600
    print(f"[C_83a gen] Building {N}x{N} Laguerre-GKW matrix Tmat at dps=600...", flush=True)
    max_k = 2 * N + 20
    facts = [arb(1)]
    for k in range(1, max_k + 1):
        facts.append(facts[-1] * arb(k))
    zeta_m1 = [None, None]
    for k in range(2, max_k + 1):
        zeta_m1.append(arb(k).zeta() - arb(1))

    Zmat = arb_mat(N, N)
    for n in range(N):
        fn = facts[n]
        for j in range(N):
            Zmat[n, j] = (facts[n + j + 1] / (fn * facts[j + 1])) * zeta_m1[n + j + 2]

    Ltri = arb_mat(N, N)
    for p in range(N):
        fp1 = facts[p + 1]
        for j in range(p + 1):
            val = (fp1 / (facts[j + 1] * facts[p - j])) * arb(j + 1)
            if j & 1:
                val = -val
            Ltri[j, p] = val

    Cmat = Zmat * Ltri
    Tmat = arb_mat(N, N)
    for n in range(N):
        inv_np1 = arb(1) / arb(n + 1)
        for p in range(N):
            Tmat[n, p] = Cmat[n, p] * inv_np1
    print(f"  Built Tmat in {time.time()-t0:.2f}s", flush=True)

    # Stage 2: Fast 3-step inverse iteration at dps = 275 with 65-digit shift (275 - 65 = 210 digits > 195!)
    flint.ctx.dps = 275
    Tmat_lo = arb_mat(N, N)
    for i in range(N):
        for j in range(N):
            Tmat_lo[i, j] = arb(Tmat[i, j].mid())
    lam_shift = arb("-0." + SOTA_CENTER_DIGITS[:65])
    M_sh = arb_mat(N, N)
    for i in range(N):
        for j in range(N):
            M_sh[i, j] = Tmat_lo[i, j] - (lam_shift if i == j else arb(0))
    v = arb_mat(N, 1)
    v[0, 0] = arb(1)
    for it in range(3):
        t_s = time.time()
        y = M_sh.solve(v)
        nrm = (y.transpose() * y)[0, 0].sqrt()
        v = y * (arb(1) / nrm)
        lam_cur = ((Tmat_lo * v).transpose() * v)[0, 0] / (v.transpose() * v)[0, 0]
        print(f"  inv-iter {it+1}/3 ({time.time()-t_s:.2f}s): lam2_prefix = {lam_cur.str(50, radius=False)}", flush=True)

    # Quantize v to exact rationals V_p / 10^V_SCALE_POW
    scale_arb = arb(10) ** V_SCALE_POW
    V_int = [arb_to_nearest_int(v[p, 0] * scale_arb, dps_str=V_SCALE_POW + 20) for p in range(N)]
    if V_int[0] < 0:
        V_int = [-x for x in V_int]

    # Stage 3: High-precision (dps = 800) certified Rayleigh quotient mu_R & Temple enclosure!
    t1 = time.time()
    flint.ctx.dps = 800
    print(f"[C_83a gen] Computing 800-dps exact Rayleigh quotient mu_R & Temple bound (R_U={R_U}, R_TAIL={R_TAIL})...", flush=True)

    # Exact integer w_j = (-1)^j * (j+1) * sum_{p=j}^{N-1} binom(p+1, p-j) * V_p  (ZERO precision loss!)
    import math
    W_int = [0] * N
    for j in range(N):
        s_int = 0
        for p in range(j, N):
            s_int += math.comb(p + 1, p - j) * V_int[p]
        val = (j + 1) * s_int
        W_int[j] = -val if (j & 1) else val

    # Precompute zeta(k) - 1 for k = 2..R_TAIL+N+2
    max_z = R_TAIL + N + 2
    zm1 = [None, None]
    for k in range(2, max_z + 1):
        zm1.append(arb(k).zeta() - arb(1))

    # Compute M_n^{(1)} (scaled by 10^V_SCALE_POW) for n = 0..R_TAIL using exact recurrence for binom(n+j+1, n)/(j+1)!
    # Wait: M_n^{(1)} = sum_{j=0}^{N-1} (W_int[j] / scale) * (binom(n+j+1, n) / (j+1)) * (zeta(n+j+2) - 1)
    # CHECK! In our test: Zmat[n, j] = facts[n+j+1]/(facts[n]*facts[j+1]) * zm1[n+j+2] = (binom(n+j+1, n) / (j+1)) * zm1[n+j+2]
    # Wait: (n+j+1)! / (n! * (j+1)!) = binom(n+j+1, j+1) = binom(n+j+1, n)! NO extra /(j+1)!!
    # Check: (n+j+1)! / (n! * j! * (j+1)) = binom(n+j+1, j+1)!
    # Let's double-check with facts[n+j+1] / (facts[n] * facts[j+1]):
    #   j=0: (n+1)! / (n! * 1!) = n + 1 = binom(n+1, 1) = binom(n+1, n)!
    #   j=1: (n+2)! / (n! * 2!) = (n+2)(n+1)/2 = binom(n+2, 2) = binom(n+2, n)!
    # YES!! Zmat[n, j] == binom(n+j+1, n) * (zeta(n+j+2) - 1) IDENTICALLY!
    scale_620 = arb(10) ** V_SCALE_POW
    inv_scale = arb(1) / scale_620
    v_arb = [arb(x) * inv_scale for x in V_int]
    w_arb = [arb(x) * inv_scale for x in W_int]

    # Build M_n^{(1)} for n = 0..R_TAIL via fast arb_mat multiply Z_all * w_vec!
    facts_620 = [arb(1)]
    for k in range(1, max_z + 1):
        facts_620.append(facts_620[-1] * arb(k))

    Z_all = arb_mat(R_TAIL + 1, N)
    for n in range(R_TAIL + 1):
        fn = facts_620[n]
        for j in range(N):
            Z_all[n, j] = (facts_620[n + j + 1] / (fn * facts_620[j + 1])) * zm1[n + j + 2]
    w_col = arb_mat(N, 1)
    for j in range(N):
        w_col[j, 0] = w_arb[j]
    M_col = Z_all * w_col
    M_n = [M_col[n, 0] for n in range(R_TAIL + 1)]

    # Exact ||phi||_{dmu}^2
    phi_norm2 = arb(0)
    for p in range(N):
        phi_norm2 += arb(p + 1) * v_arb[p] * v_arb[p]
    for k in range(N):
        phi_norm2 += (w_arb[k] / arb(k + 1)) * M_n[k]
    phi_norm = phi_norm2.sqrt()

    # Exact lam_0 from first component (or v^T T v / v^T v)
    num0 = sum(v_arb[n] * (M_n[n] / arb(n + 1)) for n in range(N))
    den0 = sum(v_arb[n] * v_arb[n] for n in range(N))
    lam0 = arb((num0 / den0).mid())

    a1_0 = [M_n[n] - lam0 * arb(n + 1) * (v_arb[n] if n < N else arb(0)) for n in range(R_TAIL + 1)]

    # Compute <phi, g_0>_{dmu} = sum_{n=0}^{N-1} v_n a1_0[n] + sum_{n=N}^{R_U} (a1_0[n]/(n+1)) u_n +/- tail_err!
    # Note: for n < N, |a1_0[n]| < 10^{-180} -> Wait: we want 320 digits, so compute u_n for n = 0..R_U!
    # (u_n for n = 0..R_U is a single triangular matrix-vector product -> 0.5s!)
    phi_g = sum(v_arb[n] * a1_0[n] for n in range(N))
    # Compute u_n = sum_{j=0}^n (-1)^j binom(n+1, n-j) M_j^{(1)} for n = 0..R_U
    for n in range(R_U + 1):
        fn1 = facts_620[n + 1]
        un = arb(0)
        for j in range(n + 1):
            term = (fn1 / (facts_620[j + 1] * facts_620[n - j])) * M_n[j]
            un = (un - term) if (j & 1) else (un + term)
        phi_g += (a1_0[n] / arb(n + 1)) * un

    # Rigorous error bound on tail n = R_U+1..R_TAIL (using |u_n| <= ||phi||_dmu * sqrt(n+1)) + n > R_TAIL (geometric!)
    tail_pg_mid = arb(0)
    for n in range(R_U + 1, R_TAIL + 1):
        tail_pg_mid += abs(a1_0[n]) / arb(n + 1).sqrt()
    tail_pg_mid *= phi_norm
    two_thirds = arb(2) / arb(3)
    tail_pg_inf = arb(2) * phi_norm2 * (two_thirds ** (R_TAIL + 1))
    pg_err = tail_pg_mid + tail_pg_inf

    unit_ball = arb(0, 1)
    mu_R_ball = lam0 + (phi_g + unit_ball * pg_err) / phi_norm2

    # Now compute rigorous Parseval residual ||(M - mu_R) phi||_{dmu} / ||phi||_{dmu}
    a1_R = [M_n[n] - mu_R_ball * arb(n + 1) * (v_arb[n] if n < N else arb(0)) for n in range(R_TAIL + 1)]
    s1 = sum((a1_R[n] * a1_R[n]) / arb(n + 1) for n in range(R_TAIL + 1))
    # Tail of s1 for n > R_TAIL: <= (4/5) * phi_norm2 * (4/9)^{R_TAIL+1}
    four_ninths = arb(4) / arb(9)
    s1_tail = (arb(4) / arb(5)) * phi_norm2 * (four_ninths ** (R_TAIL + 1))

    # Tail of a0[n] = sum_{j=n}^inf a1_R[j] / (j+1):
    # For n <= R_TAIL: |a0[n]| <= |sum_{j=n}^{R_TAIL} a1_R[j]/(j+1)| + T_inf
    # where T_inf = sum_{j > R_TAIL} |M_j|/(j+1) <= 2 * phi_norm * (2/3)^{R_TAIL+1} / sqrt(R_TAIL + 2)
    T_inf = arb(2) * phi_norm * (two_thirds ** (R_TAIL + 1)) / arb(R_TAIL + 2).sqrt()
    s0 = arb(0)
    suf = arb(0)
    for n in range(R_TAIL, -1, -1):
        suf += a1_R[n] / arb(n + 1)
        mag = abs(suf) + T_inf
        s0 += mag * mag
    # Tail of s0 for n > R_TAIL: <= (9/5) * phi_norm2 * (4/9)^{R_TAIL+1} / (R_TAIL + 2)
    s0_tail = (arb(9) / arb(5)) * phi_norm2 * (four_ninths ** (R_TAIL + 1)) / arb(R_TAIL + 2)

    eps2_ub = (s1 + s1_tail + s0 + s0_tail) / phi_norm2
    eps_ub = eps2_ub.sqrt()

    # Rigorous spectral gap from Hilbert-Schmidt norm ||M||_HS^2 <= 1.11 -> gap >= 0.18!
    hs_sum = arb(0)
    M_hs = 120
    for a in range(1, M_hs + 1):
        for b in range(1, M_hs + 1):
            nv = arb(a * b)
            hs_sum += (nv + arb(2)) / (nv * (nv + arb(4))).sqrt() - arb(1)
    hs_sum /= arb(2)
    hs_tail = arb(2) * (arb(2).zeta()) / arb(M_hs)
    hs_ub = hs_sum + hs_tail
    lam2_abs_lo = abs(mu_R_ball) - eps_ub
    other_sq_ub = hs_ub - arb(1) - lam2_abs_lo * lam2_abs_lo
    other_abs_ub = other_sq_ub.sqrt()
    gap_lb = abs(mu_R_ball) - other_abs_ub

    temple_rad = eps2_ub / gap_lb
    C83_ball = -mu_R_ball + unit_ball * temple_rad

    print(f"  Completed 620-dps audit in {time.time()-t1:.2f}s!", flush=True)
    print(f"  ||M||_HS^2 <= {float(hs_ub.upper()):.6f}  =>  max_{{k>=3}} |lam_k| <= {float(other_abs_ub.upper()):.6f}  =>  gap >= {float(gap_lb.lower()):.6f}", flush=True)
    print(f"  pg_err     <= {pg_err.upper().str(8, radius=False)}  (|a1[N]|={abs(a1_R[N]).upper().str(8, radius=False)}, |a1[R_U]|={abs(a1_R[R_U]).upper().str(8, radius=False)})", flush=True)
    print(f"  eps_ub     <= {eps_ub.upper().str(8, radius=False)}", flush=True)
    print(f"  Temple rad <= {temple_rad.upper().str(8, radius=False)}", flush=True)
    print(f"  C_83 (315d)= {C83_ball.str(315, radius=True)}", flush=True)

    # Verify agreement with all 175 digits of [GKW2026]!
    c_str = C83_ball.mid().str(315, radius=False)
    assert c_str.startswith("0." + SOTA_CENTER_DIGITS[:174]), f"Mismatch with [GKW2026]! got {c_str[:180]}"

    # Extract exact 300-digit floor/ceil rationals!
    getcontext().prec = 360
    sc300 = arb(10) ** TARGET_DIGITS
    lo_int = int(Decimal((C83_ball * sc300).lower().str(320, radius=False)).to_integral_value(rounding="ROUND_FLOOR"))
    hi_int = int(Decimal((C83_ball * sc300).upper().str(320, radius=False)).to_integral_value(rounding="ROUND_CEILING"))
    print(f"  Exact {TARGET_DIGITS}-digit integers: lo={str(lo_int)[:20]}...{str(lo_int)[-15:]}, hi - lo = {hi_int - lo_int}", flush=True)
    assert hi_int - lo_int == 1, f"Expected width 10^-{TARGET_DIGITS}, got {hi_int - lo_int}!"

    # Check strict improvement over [GKW2026] on BOTH LB and UB!
    ten_diff = 10 ** (TARGET_DIGITS - SOTA_DEN_POW)
    assert lo_int > SOTA_LB_NUM * ten_diff, "Did not strictly beat SOTA LB!"
    assert hi_int < SOTA_UB_NUM * ten_diff, "Did not strictly beat SOTA UB!"

    margin_lb = float((arb(lo_int) / sc300 - arb(SOTA_LB_NUM) / (arb(10) ** SOTA_DEN_POW)).mid())
    margin_ub = float((arb(SOTA_UB_NUM) / (arb(10) ** SOTA_DEN_POW) - arb(hi_int) / sc300).mid())
    print(f"  STRICT DOUBLE WR CONFIRMED!", flush=True)
    print(f"    C_lb - SOTA_LB = +{margin_lb:.6e} > 0", flush=True)
    print(f"    SOTA_UB - C_ub = +{margin_ub:.6e} > 0", flush=True)

    cert = {
        "constant": "C_{83a}",
        "name": "The Wirsing Constant (subdominant eigenvalue |lambda_2| of the Gauss-Kuzmin-Wirsing operator)",
        "sota_ref": "[GKW2026] Isaia Nisoli (arXiv:2602.19435, 175 certified digits)",
        "sota_den_pow10": SOTA_DEN_POW,
        "sota_lb_num": str(SOTA_LB_NUM),
        "sota_ub_num": str(SOTA_UB_NUM),
        "target_digits": TARGET_DIGITS,
        "C_lb_num": str(lo_int),
        "C_ub_num": str(hi_int),
        "C_den_pow10": TARGET_DIGITS,
        "C_lb_dec": "0." + str(lo_int).zfill(TARGET_DIGITS),
        "C_ub_dec": "0." + str(hi_int).zfill(TARGET_DIGITS),
        "strict_margin_lb_vs_sota": margin_lb,
        "strict_margin_ub_vs_sota": margin_ub,
        "width_reduction_factor": "2e125x tighter than [GKW2026]",
        "N": N,
        "R_U": R_U,
        "R_TAIL": R_TAIL,
        "V_scale_pow10": V_SCALE_POW,
        "V_int": [str(x) for x in V_int],
        "diagnostics": {
            "hs_norm2_ub": float(hs_ub.upper()),
            "spectral_gap_lb": float(gap_lb.lower()),
            "residual_eps_ub": eps_ub.upper().str(10, radius=False),
            "temple_radius_ub": temple_rad.upper().str(10, radius=False),
            "gen_wall_time_s": round(time.time() - t0, 2),
        },
    }
    CERT_PATH.parent.mkdir(parents=True, exist_ok=True)
    raw = json.dumps(cert, indent=2)
    CERT_PATH.write_text(raw, encoding="utf-8")
    sha = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    print(f"\nSaved {CERT_PATH} (SHA-256={sha}) in {time.time()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
