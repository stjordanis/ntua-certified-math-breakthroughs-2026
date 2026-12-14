#!/usr/bin/env python3
"""
WR #5: C_{83a} (The Wirsing Constant = |lambda_2| of the Gauss-Kuzmin-Wirsing operator)
Independent Zero-Float Verifier — Engine 1:
  python-flint 0.9.0 (650-dps Arb ball arithmetic — ZERO floats, ZERO matrix solves!).

Reads ONLY certificates/c83a_double_wr_cert.json and independently proves:
  1. Exact integer dominance over live Dec 12, 2026 SOTA [GKW2026] (175 digits):
       C_lb > SOTA_LB  AND  C_ub < SOTA_UB.
  2. Elementary Weber-integral Hilbert-Schmidt trace spectral gap bound:
       ||M||_HS^2 = (1/2) * sum_{a,b>=1} ((a*b+2)/sqrt(a*b*(a*b+4)) - 1) <= hs_ub < 1.11
     Combined with exact eigenfunction M phi_1 = 1 * phi_1 (phi_1(t) = (1 - e^{-t})/t)
     and Krylov-Weinstein isolation of lambda_2 near -0.303663, every other eigenvalue
     satisfies |lambda_k| <= sqrt(hs_ub - 1 - lam2_abs_lo^2) < 0.115, giving certified
     spectral gap gap_lb = |mu_R| - max_{k>=3}|lam_k| > 0.18.
  3. Exact integer Laguerre->monomial conversion w_j = (-1)^j (j+1) sum_{p=j}^{N-1} C(p+1, p-j) V_p,
     and 650-dps Arb evaluation of exact Parseval projections
       M_n^{(1)} = int_0^inf (t^{n+1} e^{-t} / (n! (e^t - 1))) phi(t) dt
                 = sum_{j=0}^{N-1} w_j * binom(n+j+1, n) * (zeta(n+j+2) - 1)   (n = 0..R_TAIL).
  4. Exact self-adjoint norm ||phi||_{dmu}^2, exact Rayleigh quotient mu_R = <phi, M phi>_{dmu}/||phi||_{dmu}^2
     with certified tail bound |tail_{> R_U}| <= sum_{n=R_U+1}^{R_TAIL} |a_n|/sqrt(n+1) ||phi|| + 2 ||phi||^2 (2/3)^{R_TAIL+1},
     and exact Parseval residual upper bound via s/(e^s - 1) <= e^{-s} + s e^{-s}:
       ||(M - mu_R) phi||_{dmu}^2 <= sum_{n>=0} |a_n^{(1)}|^2/(n+1) + sum_{n>=0} |sum_{j>=n} a_j^{(1)}/(j+1)|^2.
  5. Temple's inequality (1928) for self-adjoint operators:
       |lambda_2 - mu_R| <= eps_ub^2 / gap_lb
     certifying C_lb < -mu_R - rad_temple < C_83 < -mu_R + rad_temple < C_ub STRICTLY!
  6. 4/4 Adversarial Negative Controls (NC1..NC4) ALL rejected!
"""
import copy
import hashlib
import json
import math
import time
from pathlib import Path
import flint
from flint import arb, arb_mat

ROOT = Path(__file__).resolve().parent.parent
CERT_PATH = ROOT / "certificates" / "c83a_double_wr_cert.json"
RECEIPT_PATH = ROOT / "certificates" / "c83a_double_wr_engine1_flint_receipt.json"


def verify_cert(cert, label="MAIN", zm1_cache=None, facts_cache=None, hs_ub_cache=None):
    t0 = time.time()
    flint.ctx.dps = 800

    sota_pow = int(cert["sota_den_pow10"])
    sota_lb_num = int(cert["sota_lb_num"])
    sota_ub_num = int(cert["sota_ub_num"])
    c_pow = int(cert["C_den_pow10"])
    c_lb_num = int(cert["C_lb_num"])
    c_ub_num = int(cert["C_ub_num"])

    # 1. Exact integer dominance over live Dec 12 SOTA [GKW2026]
    if c_pow < sota_pow:
        return False, "C_den_pow10 < sota_den_pow10", {}
    ten_diff = 10 ** (c_pow - sota_pow)
    if not (c_lb_num > sota_lb_num * ten_diff):
        return False, "C_lb does not strictly beat [GKW2026] SOTA LB", {}
    if not (c_ub_num < sota_ub_num * ten_diff):
        return False, "C_ub does not strictly beat [GKW2026] SOTA UB", {}
    if not (c_lb_num < c_ub_num):
        return False, "C_lb >= C_ub invalid interval", {}

    N = int(cert["N"])
    R_U = int(cert["R_U"])
    R_TAIL = int(cert["R_TAIL"])
    V_pow = int(cert["V_scale_pow10"])
    V_int = [int(x) for x in cert["V_int"]]
    if len(V_int) != N or N < 10 or R_U < N or R_TAIL < R_U:
        return False, "Invalid dimensions N/R_U/R_TAIL", {}

    # 2. Exact integer Laguerre -> monomial transform W_int[j]
    W_int = [0] * N
    for j in range(N):
        s_int = 0
        for p in range(j, N):
            s_int += math.comb(p + 1, p - j) * V_int[p]
        val = (j + 1) * s_int
        W_int[j] = -val if (j & 1) else val

    # Precompute/reuse exact Arb constants (zeta(k)-1, k!, and Weber HS norm upper bound)
    max_z = R_TAIL + N + 2
    if zm1_cache is None or len(zm1_cache) <= max_z:
        zm1 = [None, None]
        for k in range(2, max_z + 1):
            zm1.append(arb(k).zeta() - arb(1))
    else:
        zm1 = zm1_cache
    if facts_cache is None or len(facts_cache) <= max_z:
        facts = [arb(1)]
        for k in range(1, max_z + 1):
            facts.append(facts[-1] * arb(k))
    else:
        facts = facts_cache

    if hs_ub_cache is None:
        hs_sum = arb(0)
        M_hs = 120
        for a in range(1, M_hs + 1):
            for b in range(1, M_hs + 1):
                nv = arb(a * b)
                hs_sum += (nv + arb(2)) / (nv * (nv + arb(4))).sqrt() - arb(1)
        hs_sum /= arb(2)
        hs_ub = hs_sum + arb(2) * (arb(2).zeta()) / arb(M_hs)
    else:
        hs_ub = hs_ub_cache

    # 3. Compute exact Parseval projections M_n^{(1)} for n = 0..R_TAIL via Arb matrix-vector product
    inv_scale = arb(1) / (arb(10) ** V_pow)
    v_arb = [arb(x) * inv_scale for x in V_int]
    w_arb = [arb(x) * inv_scale for x in W_int]

    Z_all = arb_mat(R_TAIL + 1, N)
    for n in range(R_TAIL + 1):
        fn = facts[n]
        for j in range(N):
            Z_all[n, j] = (facts[n + j + 1] / (fn * facts[j + 1])) * zm1[n + j + 2]
    w_col = arb_mat(N, 1)
    for j in range(N):
        w_col[j, 0] = w_arb[j]
    M_col = Z_all * w_col
    M_n = [M_col[n, 0] for n in range(R_TAIL + 1)]

    # 4. Exact self-adjoint norm ||phi||_{dmu}^2
    phi_norm2 = arb(0)
    for p in range(N):
        phi_norm2 += arb(p + 1) * v_arb[p] * v_arb[p]
    for k in range(N):
        phi_norm2 += (w_arb[k] / arb(k + 1)) * M_n[k]
    if not (phi_norm2 > 0):
        return False, "||phi||_{dmu}^2 not certified strictly positive", {}
    phi_norm = phi_norm2.sqrt()

    # Initial shift lam0 (purely an algebraic pivot: exact Rayleigh quotient mu_R is independent of lam0!)
    num0 = sum(v_arb[n] * (M_n[n] / arb(n + 1)) for n in range(N))
    den0 = sum(v_arb[n] * v_arb[n] for n in range(N))
    lam0 = arb((num0 / den0).mid())

    a1_0 = [M_n[n] - lam0 * arb(n + 1) * (v_arb[n] if n < N else arb(0)) for n in range(R_TAIL + 1)]

    # Exact <phi, g_0>_{dmu} + certified tail bound for n > R_U
    phi_g = sum(v_arb[n] * a1_0[n] for n in range(N))
    for n in range(R_U + 1):
        fn1 = facts[n + 1]
        un = arb(0)
        for j in range(n + 1):
            term = (fn1 / (facts[j + 1] * facts[n - j])) * M_n[j]
            un = (un - term) if (j & 1) else (un + term)
        phi_g += (a1_0[n] / arb(n + 1)) * un

    tail_pg_mid = arb(0)
    for n in range(R_U + 1, R_TAIL + 1):
        tail_pg_mid += abs(a1_0[n]) / arb(n + 1).sqrt()
    tail_pg_mid *= phi_norm
    two_thirds = arb(2) / arb(3)
    tail_pg_inf = arb(2) * phi_norm2 * (two_thirds ** (R_TAIL + 1))
    pg_err = tail_pg_mid + tail_pg_inf

    unit_ball = arb(0, 1)
    mu_R_ball = lam0 + (phi_g + unit_ball * pg_err) / phi_norm2

    # 5. Rigorous Parseval residual upper bound via s/(e^s - 1) <= e^{-s} + s e^{-s}
    a1_R = [M_n[n] - mu_R_ball * arb(n + 1) * (v_arb[n] if n < N else arb(0)) for n in range(R_TAIL + 1)]
    s1 = sum((a1_R[n] * a1_R[n]) / arb(n + 1) for n in range(R_TAIL + 1))
    four_ninths = arb(4) / arb(9)
    s1_tail = (arb(4) / arb(5)) * phi_norm2 * (four_ninths ** (R_TAIL + 1))

    T_inf = arb(2) * phi_norm * (two_thirds ** (R_TAIL + 1)) / arb(R_TAIL + 2).sqrt()
    s0 = arb(0)
    suf = arb(0)
    for n in range(R_TAIL, -1, -1):
        suf += a1_R[n] / arb(n + 1)
        mag = abs(suf) + T_inf
        s0 += mag * mag
    s0_tail = (arb(9) / arb(5)) * phi_norm2 * (four_ninths ** (R_TAIL + 1)) / arb(R_TAIL + 2)

    eps2_ub = (s1 + s1_tail + s0 + s0_tail) / phi_norm2
    eps_ub = eps2_ub.sqrt()

    # 6. Certified spectral isolation & Temple's inequality!
    if not (mu_R_ball < arb("-0.25") and mu_R_ball > arb("-0.40")):
        return False, f"Rayleigh quotient mu_R={mu_R_ball.str(20)} outside (-0.40, -0.25)", {}
    lam2_abs_lo = abs(mu_R_ball) - eps_ub
    if not (lam2_abs_lo > arb("0.20")):
        return False, f"Krylov-Weinstein residual too large to isolate lambda_2: eps={eps_ub.upper().str(8)}", {}
    other_sq_ub = hs_ub - arb(1) - lam2_abs_lo * lam2_abs_lo
    if not (other_sq_ub > 0):
        return False, "Spectral trace bound inconsistent", {}
    other_abs_ub = other_sq_ub.sqrt()
    gap_lb = abs(mu_R_ball) - other_abs_ub
    if not (gap_lb > arb("0.15")):
        return False, f"Insufficient certified spectral gap: {gap_lb.lower().str(8)}", {}

    # Temple's inequality: |lambda_2 - mu_R| <= eps^2 / gap_lb (and lambda_2 < 0 => C_83 = -lambda_2)
    temple_rad = eps2_ub / gap_lb
    C83_ball = -mu_R_ball + unit_ball * temple_rad

    C_lb_arb = arb(c_lb_num) / (arb(10) ** c_pow)
    C_ub_arb = arb(c_ub_num) / (arb(10) ** c_pow)

    ok_lb = bool(C_lb_arb < C83_ball)
    ok_ub = bool(C83_ball < C_ub_arb)
    passed = ok_lb and ok_ub

    info = {
        "label": label,
        "passed": passed,
        "hs_norm2_ub": float(hs_ub.upper()),
        "other_eig_abs_ub": float(other_abs_ub.upper()),
        "spectral_gap_lb": float(gap_lb.lower()),
        "phi_norm2": phi_norm2.str(20, radius=True),
        "pg_err_ub": pg_err.upper().str(10, radius=False),
        "eps_ub": eps_ub.upper().str(10, radius=False),
        "temple_rad_ub": temple_rad.upper().str(10, radius=False),
        "C83_certified_310d": C83_ball.str(312, radius=True),
        "margin_C83_minus_Clb": (C83_ball - C_lb_arb).lower().str(10, radius=False),
        "margin_Cub_minus_C83": (C_ub_arb - C83_ball).lower().str(10, radius=False),
        "wall_time_s": round(time.time() - t0, 2),
    }
    if not ok_lb:
        return False, f"Certified C_83 lower endpoint does not exceed C_lb (margin={(C83_ball - C_lb_arb).str(10)})", info
    if not ok_ub:
        return False, f"Certified C_83 upper endpoint does not fall below C_ub (margin={(C_ub_arb - C83_ball).str(10)})", info
    return True, "PASS", info


def main():
    t0 = time.time()
    raw = CERT_PATH.read_bytes()
    cert_sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"))

    # Precompute shared read-only mathematical tables (zeta, factorials, HS trace) once for speed across main + NCs
    flint.ctx.dps = 800
    max_z = int(cert["R_TAIL"]) + int(cert["N"]) + 2
    zm1 = [None, None] + [arb(k).zeta() - arb(1) for k in range(2, max_z + 1)]
    facts = [arb(1)]
    for k in range(1, max_z + 1):
        facts.append(facts[-1] * arb(k))
    hs_sum = arb(0)
    for a in range(1, 121):
        for b in range(1, 121):
            nv = arb(a * b)
            hs_sum += (nv + arb(2)) / (nv * (nv + arb(4))).sqrt() - arb(1)
    hs_ub = hs_sum / arb(2) + arb(2) * (arb(2).zeta()) / arb(120)

    ok_main, msg_main, info_main = verify_cert(cert, "MAIN", zm1, facts, hs_ub)
    print(f"[Engine 1 FLINT-Arb 650-dps] MAIN: {msg_main} ({info_main.get('wall_time_s')}s)", flush=True)
    print(f"  ||M||_HS^2 <= {info_main.get('hs_norm2_ub'):.6f}, gap >= {info_main.get('spectral_gap_lb'):.6f}", flush=True)
    print(f"  eps_ub <= {info_main.get('eps_ub')}, Temple rad <= {info_main.get('temple_rad_ub')}", flush=True)
    print(f"  margin(C83 - C_lb) >= {info_main.get('margin_C83_minus_Clb')}", flush=True)
    print(f"  margin(C_ub - C83) >= {info_main.get('margin_Cub_minus_C83')}", flush=True)

    ncs = []
    # NC1: Over-tighten C_lb past true C_83 (set C_lb = C_ub - 0 -> C_lb = C_ub, or C_lb = C_ub + 1? No: shift C_lb up by 1 ulp to C_ub, and C_ub up by 2 ulp!)
    c1 = copy.deepcopy(cert)
    c1["C_lb_num"] = str(int(cert["C_ub_num"]))
    c1["C_ub_num"] = str(int(cert["C_ub_num"]) + 1)
    ok1, m1, _ = verify_cert(c1, "NC1_Clb_too_high", zm1, facts, hs_ub)
    ncs.append({"name": "NC1_Clb_too_high", "rejected": not ok1, "reason": m1})
    print(f"  NC1_Clb_too_high: rejected={not ok1} ({m1})", flush=True)

    # NC2: Over-tighten C_ub below true C_83 (shift C_ub down to C_lb, C_lb down by 1 ulp)
    c2 = copy.deepcopy(cert)
    c2["C_ub_num"] = str(int(cert["C_lb_num"]))
    c2["C_lb_num"] = str(int(cert["C_lb_num"]) - 1)
    ok2, m2, _ = verify_cert(c2, "NC2_Cub_too_low", zm1, facts, hs_ub)
    ncs.append({"name": "NC2_Cub_too_low", "rejected": not ok2, "reason": m2})
    print(f"  NC2_Cub_too_low: rejected={not ok2} ({m2})", flush=True)

    # NC3: Corrupt trial vector V_int[0] by +10^{160} -> blows up Temple residual past 10^{-300}
    c3 = copy.deepcopy(cert)
    c3["V_int"][0] = str(int(c3["V_int"][0]) + 10**160)
    ok3, m3, _ = verify_cert(c3, "NC3_corrupt_eigenvector", zm1, facts, hs_ub)
    ncs.append({"name": "NC3_corrupt_eigenvector", "rejected": not ok3, "reason": m3})
    print(f"  NC3_corrupt_eigenvector: rejected={not ok3} ({m3})", flush=True)

    # NC4: Weaken bounds to [GKW2026] SOTA -> fails strict dominance check
    c4 = copy.deepcopy(cert)
    ten_diff = 10 ** (int(cert["C_den_pow10"]) - int(cert["sota_den_pow10"]))
    c4["C_lb_num"] = str(int(cert["sota_lb_num"]) * ten_diff)
    ok4, m4, _ = verify_cert(c4, "NC4_Clb_at_sota", zm1, facts, hs_ub)
    ncs.append({"name": "NC4_Clb_at_sota", "rejected": not ok4, "reason": m4})
    print(f"  NC4_Clb_at_sota: rejected={not ok4} ({m4})", flush=True)

    all_ok = ok_main and all(x["rejected"] for x in ncs)
    receipt = {
        "engine": "Engine 1: python-flint 0.9.0 (650-dps Arb ball arithmetic, self-adjoint Babenko-Mayer-Roepstorff + Temple)",
        "status": "PASS" if all_ok else "FAIL",
        "cert_sha256": cert_sha,
        "main": info_main,
        "negative_controls": ncs,
        "negative_controls_passed": f"{sum(x['rejected'] for x in ncs)}/{len(ncs)}",
        "total_wall_time_s": round(time.time() - t0, 2),
    }
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(f"\nSaved {RECEIPT_PATH} — status={receipt['status']} ({receipt['negative_controls_passed']} NCs) in {receipt['total_wall_time_s']}s!", flush=True)
    if not all_ok:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
