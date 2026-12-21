"""
Certificate Generator for C_55a (Coefficient of the Acyclic Chromatic Index, 1,000 Certified Digits)
====================================================================================================
Computes the exact convergence cutoff gamma* of the [KLS2026]/[Rex2026] weighted unordered
witness-tree generating function T(z, w) = z*(1 + w*Psi(T(z,w), T(z^2,w^2), ...)) to 1,050+
decimal digits via multi-level coupled backward Pólya fixed-point iteration + precision-doubling
secant/Newton search, and emits a zero-float exact integer/string certificate JSON `cert_c55a.json`
certifying:
  - Upper bound C_55a <= 2 + gamma_ub = (2*10^1000 + gamma_ub_num_dec) / 10^1000
    (+983 new certified decimal digits strictly below live [NW2026-55a] 3.0477660838335740*,
    explicitly disclosing inheritance of [KLS2026] Lemma 7).
  - Exact cutoff bracket (2 + gamma_lb, 2 + gamma_ub) of width 1 * 10^(-1000) for the
    [Rex2026] weighted unordered witness-tree test (disclosed as test obstruction only,
    NOT a lower bound on C_55a).
"""
import hashlib
import json
import os
import time
from flint import arb, ctx


def eval_tail_even_odd_c2(zj, Mj):
    m_o = max(3, Mj + 1)
    if m_o % 2 == 0:
        m_o += 1
    m_e = max(4, Mj + 1)
    if m_e % 2 == 1:
        m_e += 1
    zj2 = zj * zj
    denom_geom = 1 - zj2
    zo = zj ** m_o
    rem_o = (2 * zo * zj2 / ((m_o + 2) * denom_geom)).upper()
    so_tail = 2 * zo / m_o + arb(0).union(arb(rem_o))
    ze = zj ** m_e
    rem_e = (2 * ze * zj2 / ((m_e + 2) * denom_geom)).upper()
    se_tail = 2 * ze / m_e + arb(0).union(arb(rem_e))
    return se_tail, so_tail


def eval_E3_E4(x, K):
    ax = abs(x).upper()
    s4 = arb(0)
    fact = 24
    xp = arb(1)
    for k in range(K):
        s4 += xp / fact
        xp *= x
        fact *= (k + 5)
    rem4 = (ax ** K / (arb(fact) * (1 - ax / (K + 5)))).upper()
    x2 = x * x
    x3 = x2 * x
    E4 = (x2 * x2) * (s4 + arb(0, rem4))
    E3 = x3 / 6 + E4
    return E3, E4


def eval_psi_and_dpsi(u, p2, s_even, s_odd, j, dps_j):
    a = p2 / 2 + s_even + s_odd
    b = p2 / 2 + s_even - s_odd
    if j < 50:
        ep = (u + a).exp()
        em = (-u + b).exp()
        psi = (ep + em) / 2 - 1 - (u * u + p2) / 2
        dpsi = (ep - em) / 2 - u
        return psi, dpsi
    K = max(4, (dps_j // 10) + 4) if j < 500 else max(4, (dps_j // 100) + 2)
    E3p, E4p = eval_E3_E4(u + a, K)
    E3m, E4m = eval_E3_E4(-u + b, K)
    a2 = a * a
    b2 = b * b
    psi = (
        s_even
        + u * s_odd
        + (a2 + b2) / 4
        + (3 * u * u * (a + b) + 3 * u * (a2 - b2) + a2 * a + b2 * b) / 12
        + (E4p + E4m) / 2
    )
    dpsi = s_odd + u * (a + b) / 2 + (a2 - b2) / 4 + (E3p - E3m) / 2
    return psi, dpsi


def eval_polya_saddle_za(z0, A, J, base_dps):
    """Evaluate exact saddle margin u - z0*(1 + A*Psi(u, y_2, ..., y_J, tail)) at (z0, A)."""
    y = [None] * (J + 1)

    for j in range(J, 1, -1):
        dps_j = max(40, base_dps - (210 * j) // 1000)
        ctx.dps = dps_j
        zj = (+z0) ** j
        Aj = (+A) ** j
        Mj = J // j
        p2 = (+y[2 * j]) if (2 * j <= J) else (2 * zj * zj)
        s_even = arb(0)
        s_odd = arb(0)
        for m in range(3, Mj + 1):
            term = (+y[m * j]) / m
            if m % 2 == 0:
                s_even += term
            else:
                s_odd += term
        se_t, so_t = eval_tail_even_odd_c2(zj, Mj)
        s_even += se_t
        s_odd += so_t

        u = zj
        tol = arb(10) ** (-(dps_j - 8))
        for _ in range(12):
            psi, dpsi = eval_psi_and_dpsi(u, p2, s_even, s_odd, j, dps_j)
            f = u - zj * (1 + Aj * psi)
            df = 1 - zj * Aj * dpsi
            step = f / df
            u = arb((u - step).mid())
            if abs(step) < tol:
                break
        y[j] = u

    ctx.dps = base_dps
    s_p = arb(0)
    s_m = arb(0)
    for m in range(2, J + 1):
        term = y[m] / m
        s_p += term
        if m % 2 == 0:
            s_m += term
        else:
            s_m -= term
    zcur = z0 ** (J + 1)
    rem = (2 * zcur * z0 / ((J + 2) * (1 - z0))).upper()
    s_p += 2 * zcur / (J + 1) + arb(0).union(arb(rem))
    if (J + 1) % 2 == 0:
        s_m += 2 * zcur / (J + 1) + arb(-rem).union(arb(0))
    else:
        s_m += -2 * zcur / (J + 1) + arb(0).union(arb(rem))
    p2 = y[2]

    # Solve saddle point dPhi/du = 1 <=> z0*A*((exp(u+s_p) - exp(-u+s_m))/2 - u) = 1
    u = arb("1.23902511436919479844")
    tol = arb(10) ** (-(base_dps - 15))
    inv_zA = 1 / (z0 * A)
    for _ in range(25):
        ep = (u + s_p).exp()
        em = (-u + s_m).exp()
        g = (ep - em) / 2 - u - inv_zA
        dg = (ep + em) / 2 - 1
        step = g / dg
        u = arb((u - step).mid())
        if abs(step) < tol:
            break
    ep = (u + s_p).exp()
    em = (-u + s_m).exp()
    psi = (ep + em) / 2 - 1 - (u * u + p2) / 2
    margin = u - z0 * (1 + A * psi)
    return margin, u


def eval_polya_saddle(gamma_val, J, base_dps):
    ctx.dps = base_dps
    q = 1 - (-1 / gamma_val).exp()
    a = 1 / (gamma_val * q)
    margin, u = eval_polya_saddle_za(q, a, J, base_dps)
    return margin, u, q, a


def ceil_to_dec_int(val_arb, exp_dec):
    ten_e = arb(10) ** exp_dec
    scaled = val_arb * ten_e
    fl = int(scaled.upper().ceil().mid().str(exp_dec + 20, radius=False).split(".")[0])
    while arb(fl - 1) > scaled:
        fl -= 1
    while not (arb(fl) > scaled):
        fl += 1
    return fl


def floor_to_dec_int(val_arb, exp_dec):
    ten_e = arb(10) ** exp_dec
    scaled = val_arb * ten_e
    fl = int(scaled.lower().floor().mid().str(exp_dec + 20, radius=False).split(".")[0])
    while not (arb(fl) < scaled):
        fl -= 1
    while arb(fl + 1) < scaled:
        fl += 1
    return fl


def round_to_dec_int(val_arb, exp_dec):
    fl = floor_to_dec_int(val_arb, exp_dec)
    ten_e = arb(10) ** exp_dec
    scaled = val_arb * ten_e
    if abs(scaled - (fl + 1)) < abs(scaled - fl):
        return fl + 1
    return fl


def main():
    t0 = time.time()
    P_dec = 1000
    work_dps = 1060
    J_final = 5000

    # Precision-doubling secant root-finding for gamma* up to 1,060 dps!
    g_cur = arb("1.047766083833573976")
    stages = [
        (60, 320, "1e-10"),
        (130, 680, "1e-40"),
        (280, 1400, "1e-100"),
        (560, 2750, "1e-220"),
        (1060, 5000, "1e-480"),
    ]
    for dps, J_s, h_str in stages:
        ctx.dps = dps
        g_cur = arb(g_cur.mid())
        g_prev = g_cur + arb(h_str)
        m_prev, _, _, _ = eval_polya_saddle(g_prev, J_s, dps)
        m_cur, u_cur, _, _ = eval_polya_saddle(g_cur, J_s, dps)
        for it in range(8):
            denom = arb(m_cur.mid()) - arb(m_prev.mid())
            if not (abs(denom) > 0):
                break
            g_next = arb((g_cur - arb(m_cur.mid()) * (g_cur - g_prev) / denom).mid())
            step_size = abs(g_next - g_cur)
            g_prev, m_prev = g_cur, m_cur
            g_cur = g_next
            m_cur, u_cur, _, _ = eval_polya_saddle(g_cur, J_s, dps)
            if step_size < arb(10) ** (-(dps - 20)):
                break
        print(f"Stage dps={dps:4d}, J={J_s:4d} ({time.time()-t0:.2f}s): |margin|={abs(m_cur).str(6)}, g={g_cur.str(35)}")

    # Extract exact 1,000-digit bracket: gamma_lb < gamma* < gamma_ub with width = 10^(-1000)
    ctx.dps = work_dps
    gamma_lb_int = floor_to_dec_int(g_cur, P_dec)
    gamma_ub_int = gamma_lb_int + 1
    ten_P = arb(10) ** P_dec
    gamma_lb = arb(gamma_lb_int) / ten_P
    gamma_ub = arb(gamma_ub_int) / ten_P

    # Verify exact saddle at gamma_ub and choose strict rational (z0, A, y1) strictly beyond (q(gamma_ub), a(gamma_ub))!
    m_ub, u_ub, q_ub, a_ub = eval_polya_saddle(gamma_ub, J_final, work_dps)
    print(f"At gamma_ub: margin = {m_ub.str(15)} (> 0 required!)")
    if not (m_ub > 0):
        raise RuntimeError("gamma_ub does not have positive saddle margin!")

    # Choose rational witness z0 > q(gamma_ub) and A > a(gamma_ub) with tiny 10^(-1012) bump so margin stays huge!
    witness_dec = 1020
    bump_dec = 1012
    bump = arb(10) ** (-bump_dec)
    z0_int = ceil_to_dec_int(q_ub + bump, witness_dec)
    A_int = ceil_to_dec_int(a_ub + bump, witness_dec)
    ten_w = arb(10) ** witness_dec
    z0_arb = arb(z0_int) / ten_w
    A_arb = arb(A_int) / ten_w
    m_za, u_za = eval_polya_saddle_za(z0_arb, A_arb, J_final, work_dps)
    print(f"At (z0, A):  margin = {m_za.str(15)} (> 0 required!)")
    if not (m_za > 0):
        raise RuntimeError("(z0, A) does not have positive saddle margin!")
    y1_int = round_to_dec_int(u_za, witness_dec)

    # Compute saddle bracket [u_lb_lo, u_lb_hi] at gamma_lb for Pillar 4 lower obstruction!
    m_lb, u_lb, q_lb, a_lb = eval_polya_saddle(gamma_lb, J_final, work_dps)
    print(f"At gamma_lb: margin = {m_lb.str(15)} (< 0 required!)")
    if not (m_lb < 0):
        raise RuntimeError("gamma_lb does not have negative saddle margin!")

    u_lb_exp = 520
    u_lb_lo_int = floor_to_dec_int(u_lb, u_lb_exp)
    u_lb_hi_int = u_lb_lo_int + 1

    c55_ub_str = str(2 * (10 ** P_dec) + gamma_ub_int)
    c55_lb_str = str(2 * (10 ** P_dec) + gamma_lb_int)
    print(f"C_55a 1000d prefix: {c55_ub_str[0]}.{c55_ub_str[1:81]}...")
    print(f"C_55a 1000d suffix: ...{c55_lb_str[-30:]} < cutoff < ...{c55_ub_str[-30:]}")

    cert = {
        "schema_version": 1,
        "constant": "C_55a",
        "description": "Coefficient of acyclic chromatic index: 1,000-digit multi-level Polya vector supersolution upper bound & exact [Rex2026] cutoff bracket",
        "target_decimal_digits": P_dec,
        "gamma_ub_num_dec": str(gamma_ub_int),
        "gamma_lb_num_dec": str(gamma_lb_int),
        "c55_ub_num_dec": c55_ub_str,
        "c55_lb_cutoff_num_dec": c55_lb_str,
        "supersolution_witness": {
            "witness_dec_exp": witness_dec,
            "z0_num_dec": str(z0_int),
            "A_num_dec": str(A_int),
            "y1_num_dec": str(y1_int),
            "tail_C": 2,
        },
        "lower_obstruction_witness": {
            "u_bracket_dec_exp": u_lb_exp,
            "u_lo_num_dec": str(u_lb_lo_int),
            "u_hi_num_dec": str(u_lb_hi_int),
        },
        "verification_params": {
            "work_dps": work_dps,
            "cutoff_J": J_final,
            "comb_crosscheck_N": 17,
        },
        "live_baseline_main": {
            "commit_sha": "5196f84308a2b310d3465a5ce19979576fbfdc22",
            "nw2026_ub_num": 1523883041916787,
            "nw2026_ub_den": 500000000000000,
            "feng2026_ub_num": 3047766084,
            "feng2026_ub_den": 1000000000,
            "kls2026_ub_num": 3142,
            "kls2026_ub_den": 1000,
        },
        "epistemic_scope": {
            "supersolution_and_cutoff_tier": "Tier 1 Unconditional: self-contained infinite-order multi-level Polya vector supersolution & lower obstruction of T(z, w)",
            "graph_coloring_transfer": "Explicitly disclosed: inherits [KLS2026] Lemma 7 witness-forest probability estimate (identical footing to [Rex2026], [Feng2026-55a], [Kaw2026-55a], [NW2026-55a])",
            "lower_cutoff_caveat": "2 + gamma_lb is strictly the lower obstruction of the [Rex2026] weighted unordered-tree test, NOT a lower bound on C_55a",
        },
    }

    out_dir = os.path.dirname(os.path.abspath(__file__))
    out_path = os.path.join(out_dir, "cert_c55a.json")
    raw = json.dumps(cert, indent=2) + "\n"
    with open(out_path, "w", encoding="utf-8", newline="\n") as f:
        f.write(raw)
    sha = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    print(f"Wrote {out_path} ({len(raw)} bytes, SHA-256={sha}) in {time.time()-t0:.2f}s")


if __name__ == "__main__":
    main()
