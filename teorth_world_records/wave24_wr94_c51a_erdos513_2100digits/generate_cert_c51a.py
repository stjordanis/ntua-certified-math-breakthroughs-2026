"""
Generator for Certified 2,100-Digit Lower Bound on C_51a (Erdos Maximum-Term Constant)
======================================================================================
Erdos Problem #513:
  C_51a = sup_f liminf_{r -> inf} mu(r, f) / M(r, f)
over all transcendental entire functions f.

By He-Tang [HT2026] Theorem 2.8 (proved unconditionally for every complex parameter
q = eps / K with 0 < |q| < 1 via the scaling identity of k_q(z) = sum_{n in Z} q^{T_n} z^n
and the Maximum Modulus Principle on the annulus 1 <= |w| <= 1/|q|; also formalized in
Lean 4 from first principles by [Du2026-51a]):
  C_51a >= beta(f_q) = 1 / max_{theta in [0, pi/2]} |P_q(theta)|,
where
  P_q(theta) = 2 * sum_{n=0}^{inf} q^{n(n+1)/2} cos((2n + 1) theta).

This script computes the 2,130-digit minimax optimal parameter q* = x* + i y* of the
two-parameter He-Tang family via precision-doubling Newton iteration on the 3x3
equioscillation KKT system:
  F(0; x, y) - F(theta_1; x, y) = 0,
  F_theta(theta_1; x, y) = 0,
  F_x(0) F_y(theta_1) - F_y(0) F_x(theta_1) = 0,
where F(theta; x, y) = |P_q(theta)|^2, rounds q* to an exact dyadic Gaussian rational
q = (q_re_num + i * q_im_num) / 2^q_scale_bits, brackets the unique interior peak
theta_1* in (theta_lo, theta_hi) of width 2^(-th_scale_bits), and emits the exact
zero-float certificate `cert_c51a.json` certifying a 2,100-decimal-digit unconditional
lower bound C_51a > beta_lo_num_dec / 10^2100 (+2,000 new certified decimal digits over
live teorth/optimizationproblems main [Tir2026-51a-v2] 100-digit bound).
"""
import hashlib
import json
from pathlib import Path
import time
from flint import arb, acb, arb_mat, ctx

OUT_DIR = Path(__file__).resolve().parent
CERT_PATH = OUT_DIR / "cert_c51a.json"

# Live upstream lower bounds on teorth/optimizationproblems main (5196f843, 2026-12-21):
TIR2026_LB_100 = int(
    "58507881967451359318240387243937635290472934985183"
    "80597609699394478025833748517738810673894597904641"
)
TIR2026_P = 100


def eval_P_jets(q_acb, th_arb, N):
    """Evaluate P, P_th, P_th2, P_q, P_q_th for truncated series 0..N."""
    P = acb(0)
    P_th = acb(0)
    P_th2 = acb(0)
    P_q = acb(0)
    P_q_th = acb(0)
    qn = acb(1)
    qpow = acb(1)
    for n in range(N + 1):
        T = (n * (n + 1)) // 2
        if n > 0:
            qpow_m1 = qpow * qn
            qn = qn * q_acb
            qpow = qpow * qn
        else:
            qpow_m1 = acb(0)
        k = 2 * n + 1
        ang = arb(k) * th_arb
        c = ang.cos()
        s = ang.sin()
        P += qpow * c
        P_th += qpow * (-k * s)
        P_th2 += qpow * (-k * k * c)
        if T > 0:
            t_qpm1 = arb(T) * qpow_m1
            P_q += t_qpm1 * c
            P_q_th += t_qpm1 * (-k * s)
    return 2 * P, 2 * P_th, 2 * P_th2, 2 * P_q, 2 * P_q_th


def eval_F_grad(x, y, th, N):
    q = acb(x, y)
    P, P_th, _, P_q, _ = eval_P_jets(q, th, N)
    Pc = P.conjugate()
    F = P.real * P.real + P.imag * P.imag
    F_th = 2 * (Pc * P_th).real
    F_x = 2 * (Pc * P_q).real
    F_y = -2 * (Pc * P_q).imag
    return F, F_th, F_x, F_y


def eval_F_rigorous(q_acb, th_arb, N):
    """Rigorous Arb enclosure of F(th), F'(th), F''(th) including exact geometric tails."""
    r = abs(q_acb).upper()
    if not (r > 0 and r < arb(29) / arb(100)):
        raise ValueError("Expected 0 < |q| < 29/100")

    P = acb(0)
    P1 = acb(0)
    P2 = acb(0)
    qn = acb(1)
    qpow = acb(1)
    for n in range(N + 1):
        if n > 0:
            qn = qn * q_acb
            qpow = qpow * qn
        k = 2 * n + 1
        ang = arb(k) * th_arb
        c = ang.cos()
        s = ang.sin()
        P += qpow * c
        P1 += qpow * (-k * s)
        P2 += qpow * (-k * k * c)
    P *= 2
    P1 *= 2
    P2 *= 2

    T_next = ((N + 1) * (N + 2)) // 2
    r_T = r ** T_next
    rho = r ** (N + 2)
    one_m_rho = 1 - rho
    c_lead = arb(2 * N + 3)

    t0 = 2 * r_T / one_m_rho
    t1 = 2 * c_lead * r_T / (one_m_rho * one_m_rho)
    t2 = 2 * c_lead * c_lead * (1 + rho) * r_T / (one_m_rho ** 3)

    P_err = acb(arb(0, t0), arb(0, t0))
    P1_err = acb(arb(0, t1), arb(0, t1))
    P2_err = acb(arb(0, t2), arb(0, t2))

    P = P + P_err
    P1 = P1 + P1_err
    P2 = P2 + P2_err

    Pr, Pi = P.real, P.imag
    P1r, P1i = P1.real, P1.imag
    P2r, P2i = P2.real, P2.imag

    F = Pr * Pr + Pi * Pi
    F1 = 2 * (Pr * P1r + Pi * P1i)
    F2 = 2 * (P1r * P1r + P1i * P1i + Pr * P2r + Pi * P2i)
    return F, F1, F2


def kkt_residual(x, y, th, N):
    F0, _, Fx0, Fy0 = eval_F_grad(x, y, arb(0), N)
    Ft, Fth, Fxt, Fyt = eval_F_grad(x, y, th, N)
    return [F0 - Ft, Fth, Fx0 * Fyt - Fy0 * Fxt]


def solve_minimax_kkt():
    """Precision-doubling Newton solver for (x*, y*, th*) to ~2,200 decimal digits."""
    # Seed from 35-digit rational parameter in [Tir2026-51a]
    x_str = "-0.19120570938959226817781550399275126"
    y_str = "-0.20489743098086011847799113990568698"
    th_str = "0.645541551992595636571576000138"

    stages = [
        (160, 32, 35),
        (360, 44, 90),
        (760, 60, 200),
        (1560, 82, 420),
        (2350, 98, 900),
    ]
    x = arb(x_str)
    y = arb(y_str)
    th = arb(th_str)

    for dps, N_ser, fd_exp in stages:
        ctx.dps = dps
        x = arb(x.mid())
        y = arb(y.mid())
        th = arb(th.mid())
        eps = arb(10) ** (-fd_exp)
        for it in range(6):
            r0 = kkt_residual(x, y, th, N_ser)
            max_r = max(abs(r0[0]), abs(r0[1]), abs(r0[2]))
            if max_r < arb(10) ** (-(dps - 40)):
                break
            J = [[None] * 3 for _ in range(3)]
            vs = [x, y, th]
            for j in range(3):
                vp = list(vs)
                vp[j] = vp[j] + eps
                rp = kkt_residual(vp[0], vp[1], vp[2], N_ser)
                for i in range(3):
                    J[i][j] = (rp[i] - r0[i]) / eps
            dx = arb_mat(J).solve(arb_mat([[r0[0]], [r0[1]], [r0[2]]]))
            x = (x - dx[0, 0]).mid()
            y = (y - dx[1, 0]).mid()
            th = (th - dx[2, 0]).mid()
            if max_r < arb(10) ** (-fd_exp):
                eps = arb(10) ** (-(dps // 2))
        print(f"Stage dps={dps:4d}, N={N_ser:2d}: |res| <= {str(max_r.upper())[:20]}")
    return x, y, th


def arb_to_nearest_int(val):
    """Convert an Arb midpoint tightly containing an integer neighborhood to Python int."""
    txt = (val + arb(1) / 2).str(2600, radius=False)
    neg = txt.startswith("-")
    if neg:
        txt = txt[1:]
    if "e" in txt or "E" in txt:
        # Handle scientific notation
        mant, exp_s = txt.lower().split("e")
        exp = int(exp_s)
        if "." in mant:
            a, b = mant.split(".")
            digits = a + b
            frac_len = len(b)
        else:
            digits = mant
            frac_len = 0
        shift = exp - frac_len
        if shift >= 0:
            res = int(digits) * (10 ** shift)
        else:
            res = int(digits[: max(0, len(digits) + shift)] or "0")
    else:
        int_part = txt.split(".")[0]
        res = int(int_part) if int_part else 0
    return -res if neg else res


def main():
    t0 = time.perf_counter()
    print("=== Generating WR #94 (C_51a) 2,100-Digit Certificate ===")
    x_star, y_star, th_star = solve_minimax_kkt()

    # Exact dyadic parameter q = (q_re_num + i * q_im_num) / 2^q_scale_bits
    # q_scale_bits = 7100 (~2,137 decimal digits) keeps linear minimax loss < 10^-2135.
    q_scale_bits = 7100
    th_scale_bits = 3600  # width 2^-3600 ~ 2.4e-1084 => quadratic peak excess ~ 10^-2167
    P_dec = 2100
    N_hp = 96
    work_dps = 2300
    ctx.dps = work_dps

    scale_q = arb(1 << q_scale_bits)
    q_re_num = arb_to_nearest_int(x_star * scale_q)
    q_im_num = arb_to_nearest_int(y_star * scale_q)

    q_exact = acb(arb(q_re_num) / scale_q, arb(q_im_num) / scale_q)
    print(f"Exact dyadic q rounded at 2^-{q_scale_bits} (re_digits={len(str(abs(q_re_num)))}, im_digits={len(str(abs(q_im_num)))})")

    # Refine exact interior peak th_peak of F(th; q_exact) = |P_{q_exact}(th)|^2
    th_p = arb(th_star.mid())
    for _ in range(4):
        _, F1, F2 = eval_F_rigorous(q_exact, th_p, N_hp)
        th_p = (th_p - F1 / F2).mid()

    # Bracket th_peak in [m_lo / 2^th_scale_bits, m_hi / 2^th_scale_bits] with m_hi = m_lo + 1
    scale_th = arb(1 << th_scale_bits)
    m_mid = arb_to_nearest_int(th_p * scale_th)
    th_lo_num = m_mid - 1
    th_hi_num = m_mid + 1

    # Tighten to adjacent integers if possible
    while th_hi_num - th_lo_num > 1:
        m = (th_lo_num + th_hi_num) // 2
        _, F1_m, _ = eval_F_rigorous(q_exact, arb(m) / scale_th, N_hp)
        if F1_m > 0:
            th_lo_num = m
        elif F1_m < 0:
            th_hi_num = m
        else:
            break

    th_lo = arb(th_lo_num) / scale_th
    th_hi = arb(th_hi_num) / scale_th
    F_0, _, _ = eval_F_rigorous(q_exact, arb(0), N_hp)
    F_lo, F1_lo, _ = eval_F_rigorous(q_exact, th_lo, N_hp)
    F_hi, F1_hi, _ = eval_F_rigorous(q_exact, th_hi, N_hp)

    if not (F1_lo > 0 and F1_hi < 0):
        raise ValueError("Failed to bracket F'(th) = 0 with strict sign change")

    peak_excess = (th_hi - th_lo) * F1_lo
    F_int_ub = F_lo + peak_excess
    F_max_ub = max(F_0.upper(), F_int_ub.upper())
    beta_lb_arb = arb(1) / F_max_ub.sqrt()
    beta_ub_witness_arb = arb(1) / max(F_0.lower(), F_lo.lower()).sqrt()

    print(f"F(0)          = {str(F_0)[:50]}")
    print(f"F(th_lo)      = {str(F_lo)[:50]}")
    print(f"F'(th_lo)     = {str(F1_lo)[:25]} > 0")
    print(f"F'(th_hi)     = {str(F1_hi)[:25]} < 0")
    print(f"peak_excess   <= {str(peak_excess.upper())[:25]}")
    print(f"beta(f_q)     = {str(beta_lb_arb)[:55]}")

    tenP = arb(10) ** P_dec
    # Floor beta_lb_arb * 10^P safely by subtracting 1 if within 1e-20 of integer
    beta_scaled_lo = (beta_lb_arb * tenP).lower()
    beta_lo_int = arb_to_nearest_int(beta_scaled_lo - arb(1) / 2)
    while not (arb(beta_lo_int) / tenP < beta_lb_arb):
        beta_lo_int -= 1
    while arb(beta_lo_int + 1) / tenP < beta_lb_arb:
        beta_lo_int += 1

    # Companion upper bound on THIS witness function beta(f_q) (NOT on C_51a!)
    beta_ub_int = beta_lo_int + 1
    while not (beta_ub_witness_arb < arb(beta_ub_int) / tenP):
        beta_ub_int += 1

    # Verify strict improvement over live main [Tir2026-51a-v2] (100 digits)
    tir_scaled = TIR2026_LB_100 * (10 ** (P_dec - TIR2026_P))
    if not (beta_lo_int > tir_scaled):
        raise ValueError("Generated bound does not strictly beat live main [Tir2026-51a-v2]!")

    lo_str = str(beta_lo_int).zfill(P_dec)
    ub_str = str(beta_ub_int).zfill(P_dec)
    print(f"beta_lo ({P_dec}d): 0.{lo_str[:60]}...{lo_str[-40:]}")
    print(f"witness_ub      : 0.{ub_str[:60]}...{ub_str[-40:]}")
    print(f"Witness gap     : {beta_ub_int - beta_lo_int} * 10^(-{P_dec})")
    print(f"Margin over live Tir2026-51a-v2 (100d): +{str(beta_lo_int - tir_scaled)[:20]} * 10^(-{P_dec})")

    # Macro & concavity window parameters (exact rationals covering [0, 158/100] supset [0, pi/2]):
    #   Pillar 1 (origin concavity):   [0, 1/10],          32 uniform subintervals
    #   Pillar 3a (left complement):   [1/10, 55/100],     64 uniform subintervals
    #   Pillar 2 (interior concavity): [55/100, 72/100],   64 uniform subintervals
    #   Pillar 3b (right complement):  [72/100, 158/100], 128 uniform subintervals
    cert = {
        "schema_version": "c51a_wr94_zero_float_v1",
        "constant": "C_51a",
        "problem": "Erdos maximum-term constant (Erdos Problem #513): sup_f liminf_{r->inf} mu(r,f)/M(r,f)",
        "theorem_basis": "He-Tang [HT2026] Theorem 2.8 (unconditional for all 0 < |q| < 1; Lean-formalized in [Du2026-51a])",
        "epistemic_tier": "Tier 1 Unconditional Lower Bound (exact explicit transcendental entire function f_q)",
        "target_decimal_digits": P_dec,
        "beta_lo_num_dec": str(beta_lo_int),
        "witness_beta_ub_num_dec": str(beta_ub_int),
        "witness_ub_scope_note": "witness_beta_ub_num_dec upper-bounds beta(f_q) for this explicit function only, NOT C_51a.",
        "parameter_q": {
            "q_scale_bits": q_scale_bits,
            "q_re_num": str(q_re_num),
            "q_im_num": str(q_im_num),
        },
        "interior_peak_bracket": {
            "th_scale_bits": th_scale_bits,
            "th_lo_num": str(th_lo_num),
            "th_hi_num": str(th_hi_num),
        },
        "domain_partition": {
            "delta0_num": 1,
            "delta0_den": 10,
            "th_L_num": 55,
            "th_L_den": 100,
            "th_R_num": 72,
            "th_R_den": 100,
            "th_max_num": 158,
            "th_max_den": 100,
            "n_sub_origin_concave": 64,
            "n_sub_left_comp": 512,
            "n_sub_peak_concave": 128,
            "n_sub_right_comp": 512,
        },
        "verification_params": {
            "hp_N": N_hp,
            "hp_work_dps": 2250,
            "macro_N": 18,
            "macro_work_dps": 60,
        },
        "live_upstream_baseline": {
            "repo": "teorth/optimizationproblems",
            "main_head": "5196f84308a2b310d3465a5ce19979576fbfdc22",
            "tir2026_51a_v2_lb_100": str(TIR2026_LB_100),
            "tir2026_51a_v2_digits": TIR2026_P,
            "new_certified_digits": P_dec - TIR2026_P,
        },
    }

    payload = json.dumps(cert, indent=2, sort_keys=False) + "\n"
    CERT_PATH.write_text(payload, encoding="utf-8")
    sha = hashlib.sha256(CERT_PATH.read_bytes()).hexdigest()
    wall = time.perf_counter() - t0
    print(f"Wrote {CERT_PATH} ({CERT_PATH.stat().st_size} bytes, SHA-256={sha}) in {wall:.2f}s")


if __name__ == "__main__":
    main()
