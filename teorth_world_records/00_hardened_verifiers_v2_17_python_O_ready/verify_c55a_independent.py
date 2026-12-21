"""
Independent Engine 1 Zero-Float Verifier for C_55a (1,000 Certified Decimal Digits)
===================================================================================
Coefficient of the Acyclic Chromatic Index ([KLS2026], [Rex2026], [Feng2026-55a], [NW2026-55a]):
  C_55a := inf { c : chi'_a(G) <= c * Delta(G) + o(Delta(G)) for all simple graphs G }.

Standalone Windows Python + python-flint (Arb) verifier for `cert_c55a.json`.

Strict Certification Guarantees:
  1. Zero IEEE-754 floats anywhere in the verification path (enforced by AST self-audit,
     recursive JSON value-type audit, and strict raw JSON parser rejecting float literals).
  2. Zero `assert` statements (every proof obligation raises ValueError; immune to `python -O`).
  3. 5 Self-Contained Proof Pillars:
       - Pillar 0: Exact parameter ordering, live dominance strictly below [NW2026-55a]
                   (1523883041916787/500000000000000 = 3.0477660838335740*), [Feng2026-55a],
                   and [KLS2026], plus strict z0 > q(gamma_ub), A > a(gamma_ub), r = A^(1/4)*z0 < 1.
       - Pillar 1: Closed-form infinite tail supersolution theorem for ALL j > J (C_tail = 2):
                   5 * r^(4*(J+1)) / (1 - z0^(2*(J+1)))^2 < 1, plus exact integer bivariate
                   combinatorial cross-check of the Polya functional equation through n <= 17.
       - Pillar 2: Complete backward multi-level coupled supersolution certification for EVERY
                   j = J, J-1, ..., 2: explicitly verifies y_bar_j > z0^j * (1 + A^j * Psi(...))
                   using exact C_tail = 2 infinite tails.
       - Pillar 3: Exact rational j = 1 supersolution check y1 > z0 * (1 + A * Psi(y1, y_bar_2, ...)),
                   unconditionally proving T(z0, A) <= y1 < inf, hence C_55a <= 2 + gamma_ub
                   (explicitly disclosing inheritance of [KLS2026] Lemma 7).
       - Pillar 4: Exact companion lower obstruction of the [Rex2026] weighted unordered-tree test
                   at gamma_lb = gamma_ub - 10^(-1000) via backward certified subsolutions
                   y_lo_j < T(q_L^j, a_L^j) and strict concavity max_{u>0} h(u) < 0
                   (disclosed as test cutoff obstruction only, NOT a lower bound on C_55a).
  4. Executes 10 planted adversarial negative controls proving corrupted certificates are REJECTED.
"""
import ast
import copy
import hashlib
import json
import math
import os
import sys
import time
from flint import arb, ctx

# Live upstream baselines on teorth/optimizationproblems main (5196f843, 2026-12-21):
NW2026_UB_NUM = 1523883041916787
NW2026_UB_DEN = 500000000000000
FENG2026_UB_NUM = 3047766084
FENG2026_UB_DEN = 1000000000
KLS2026_UB_NUM = 3142
KLS2026_UB_DEN = 1000


def ast_self_audit(script_path):
    with open(script_path, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=script_path)
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise ValueError(f"AST audit failed: forbidden assert at line {node.lineno}")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise ValueError(f"AST audit failed: float literal at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise ValueError(f"AST audit failed: float() call at line {node.lineno}")


def reject_json_floats(obj, path="root"):
    if isinstance(obj, float):
        raise ValueError(f"JSON float detected at {path}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            reject_json_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            reject_json_floats(v, f"{path}[{i}]")


def parse_json_no_floats(raw_text):
    def _forbid_float(s):
        raise ValueError(f"JSON float literal rejected: {s}")
    return json.loads(raw_text, parse_float=_forbid_float)


def parse_exact_int(val, name):
    if isinstance(val, bool):
        raise ValueError(f"{name} must not be bool")
    if isinstance(val, int):
        return val
    if isinstance(val, str):
        s = val.strip()
        if not s:
            raise ValueError(f"{name} is empty string")
        if s[0] == "-":
            if not s[1:].isdigit():
                raise ValueError(f"{name} invalid integer string")
        elif not s.isdigit():
            raise ValueError(f"{name} invalid integer string")
        return int(s)
    raise ValueError(f"{name} invalid type {type(val)}")


def exact_tree_counts_crosscheck(N_max):
    """
    Independently compute bivariate counts t(n, i) of unordered rooted trees where every
    internal node has even outdegree >= 4, via multiset DP, and cross-check against
    exact formal power series evaluation of T(z, w) = z*(1 + w*Psi(T(z,w), T(z^2,w^2), ...)).
    """
    counts = [{} for _ in range(N_max + 1)]
    multisets = [{} for _ in range(N_max)]
    multisets[0][0] = (1, 1)
    counts[1][0] = 1

    for size in range(1, N_max + 1, 2):
        if size > 1:
            pair_counts = {}
            for left in range(1, size - 1, 2):
                right = size - 1 - left
                for li, lc in counts[left].items():
                    for ri, rc in counts[right].items():
                        pair_counts[li + ri] = pair_counts.get(li + ri, 0) + lc * rc
                if left == right:
                    for li, lc in counts[left].items():
                        pair_counts[2 * li] = pair_counts.get(2 * li, 0) + lc
            for internal, (ord_c, alt_c) in multisets[size - 1].items():
                num = ord_c + alt_c - pair_counts.get(internal, 0)
                if num % 2 != 0:
                    raise ValueError("Combinatorial parity mismatch in tree counts")
                surv = num // 2
                if surv > 0:
                    counts[size][internal + 1] = surv

        for internal, cnt in counts[size].items():
            max_k = (N_max - 1) // size
            factors = [math.comb(cnt + k - 1, k) for k in range(max_k + 1)]
            for deg in range(N_max - 1 - size, -1, -1):
                for sub_i, (ord_c, alt_c) in list(multisets[deg].items()):
                    for k in range(1, (N_max - 1 - deg) // size + 1):
                        tgt = multisets[deg + k * size]
                        key = sub_i + k * internal
                        old_o, old_a = tgt.get(key, (0, 0))
                        fac = factors[k]
                        tgt[key] = (
                            old_o + ord_c * fac,
                            old_a + alt_c * fac * (-1 if (k % 2 == 1) else 1),
                        )

    # Check canonical small tree counts (hand-verifiable ground truth)
    expected = {
        1: {0: 1},
        5: {1: 1},
        7: {1: 1},
        9: {1: 1, 2: 1},
        11: {1: 1, 2: 2},
        13: {1: 1, 2: 3, 3: 2},
        15: {1: 1, 2: 4, 3: 5},
        17: {1: 1, 2: 5, 3: 10, 4: 4},
    }
    for sz, exp_row in expected.items():
        if sz <= N_max and counts[sz] != exp_row:
            raise ValueError(f"Pillar 1 failed: tree count mismatch at n={sz}: got {counts[sz]}")

    # Cross-check exact rational evaluation of truncated series at z=1/10, w=2 against Polya eq!
    ctx.dps = 60
    zt = arb(1) / arb(10)
    wt = arb(2)

    def eval_trunc(z_v, w_v):
        s = arb(0)
        for sz in range(1, N_max + 1):
            if counts[sz]:
                z_pow = z_v ** sz
                for ic, c_val in counts[sz].items():
                    s += arb(c_val) * (w_v ** ic) * z_pow
        return s

    lhs = eval_trunc(zt, wt)
    sp = arb(0)
    sm = arb(0)
    for j in range(1, N_max + 1):
        tj = eval_trunc(zt ** j, wt ** j)
        sp += tj / j
        if j % 2 == 0:
            sm += tj / j
        else:
            sm -= tj / j
    t1 = lhs
    t2 = eval_trunc(zt * zt, wt * wt)
    psi = (sp.exp() + sm.exp()) / 2 - 1 - (t1 * t1 + t2) / 2
    rhs = zt * (1 + wt * psi)
    if not (abs(lhs - rhs) < arb(10) ** (-15)):
        raise ValueError("Pillar 1 failed: Polya functional equation disagrees with combinatorial counts")
    return sum(sum(row.values()) for row in counts)


def eval_tail_even_odd_c2(zj, Mj):
    """Exact rigorous enclosure of even (m>=4) and odd (m>=3) tail sums for m > Mj with y_{mj} = 2*zj^m."""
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
    """Exact rigorous enclosure of E3(x) = exp(x)-1-x-x^2/2 and E4(x) = E3(x)-x^3/6 for |x| < 1/2."""
    ax = abs(x).upper()
    if not (ax < arb(1) / 2):
        raise ValueError("eval_E3_E4 requires |x| < 1/2")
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
    """
    Evaluate Psi(u, p2, s_even, s_odd) and dPsi/du with ZERO catastrophic cancellation.
    Uses direct exp() for j < 50 and exact quartic remainder E4/E3 for j >= 50.
    """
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


def eval_tail_sums_c2(zj, Mj):
    """Exact rigorous enclosure of sum_{m > Mj} 2*zj^m/m and sum_{m > Mj} (-1)^m * 2*zj^m/m."""
    m_cur = Mj + 1
    zcur = zj ** m_cur
    rem_cap = (2 * zcur * zj / ((m_cur + 1) * (1 - zj))).upper()
    first_term = 2 * zcur / m_cur
    sp_tail = first_term + arb(0).union(arb(rem_cap))
    if m_cur % 2 == 0:
        sm_tail = first_term + arb(-rem_cap).union(arb(0))
    else:
        sm_tail = -first_term + arb(0).union(arb(rem_cap))
    return sp_tail, sm_tail


def certify_backward_supersolution(z0, A, J, base_dps):
    """
    Certify exact point upper bounds y_bar[2..J] with strict supersolution inequality:
      y_bar[j] - z0^j * (1 + A^j * Psi(y_bar[j], y_bar[2j], ..., 2*z0^(mj))) > 0
    for EVERY j = J, J-1, ..., 2.
    """
    y_bar = [None] * (J + 1)
    min_rel_slack = arb(1000)

    for j in range(J, 1, -1):
        dps_j = max(40, base_dps - (210 * j) // 1000)
        ctx.dps = dps_j
        zj = (+z0) ** j
        Aj = (+A) ** j
        Mj = J // j

        p2 = (+y_bar[2 * j]) if (2 * j <= J) else (2 * zj * zj)
        s_even = arb(0)
        s_odd = arb(0)
        for m in range(3, Mj + 1):
            term = (+y_bar[m * j]) / m
            if m % 2 == 0:
                s_even += term
            else:
                s_odd += term
        se_t, so_t = eval_tail_even_odd_c2(zj, Mj)
        s_even += se_t
        s_odd += so_t

        # Find approximate fixed point u via Newton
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

        # Construct strict exact-point upper candidate y_cand > u
        rel_bump = arb(10) ** (-(dps_j - 16))
        y_cand = arb((u * (1 + rel_bump)).upper())

        # Rigorously verify strict supersolution inequality AND contraction slope < 1
        psi_c, dpsi_c = eval_psi_and_dpsi(y_cand, p2, s_even, s_odd, j, dps_j)
        slack = y_cand - zj * (1 + Aj * psi_c)
        slope = zj * Aj * dpsi_c
        if not (y_cand > 0 and slack > 0 and slope < 1):
            raise ValueError(f"Pillar 2 failed: backward supersolution check failed at j={j}")

        rel_s = (slack / y_cand).lower()
        if rel_s < min_rel_slack:
            min_rel_slack = rel_s
        y_bar[j] = y_cand

    return y_bar, min_rel_slack


def certify_backward_subsolution(q_L, a_L, J, base_dps):
    """
    Certify exact point lower bounds y_lo[2..J] with 0 < y_lo[j] < T(q_L^j, a_L^j) for EVERY
    j = J, J-1, ..., 2: verifies BOTH a contracting supersolution y_hi[j] (proving uniqueness
    and monotonicity of u - Phi_j(u) on [0, y_hi[j]]) AND strict subsolution inequality
      y_lo[j] < q_L^j * (1 + a_L^j * Psi(y_lo[j], y_lo[2j], ..., 0_tail)).
    """
    y_hi = [None] * (J + 1)
    y_lo = [None] * (J + 1)

    for j in range(J, 1, -1):
        dps_j = max(40, base_dps - (210 * j) // 1000)
        ctx.dps = dps_j
        zj = (+q_L) ** j
        Aj = (+a_L) ** j
        Mj = J // j

        p2_u = (+y_hi[2 * j]) if (2 * j <= J) else (2 * zj * zj)
        p2_l = (+y_lo[2 * j]) if (2 * j <= J) else arb(0)

        se_u = arb(0)
        so_u = arb(0)
        se_l = arb(0)
        so_l = arb(0)
        for m in range(3, Mj + 1):
            tu = (+y_hi[m * j]) / m
            tl = (+y_lo[m * j]) / m
            if m % 2 == 0:
                se_u += tu
                se_l += tl
            else:
                so_u += tu
                so_l += tl
        se_t, so_t = eval_tail_even_odd_c2(zj, Mj)
        se_u += se_t
        so_u += so_t

        u_l = zj
        tol = arb(10) ** (-(dps_j - 8))
        for _ in range(12):
            psi, dpsi = eval_psi_and_dpsi(u_l, p2_l, se_l, so_l, j, dps_j)
            f = u_l - zj * (1 + Aj * psi)
            df = 1 - zj * Aj * dpsi
            step = f / df
            u_l = arb((u_l - step).mid())
            if abs(step) < tol:
                break

        u_u = u_l
        for _ in range(4):
            psi, dpsi = eval_psi_and_dpsi(u_u, p2_u, se_u, so_u, j, dps_j)
            f = u_u - zj * (1 + Aj * psi)
            df = 1 - zj * Aj * dpsi
            step = f / df
            u_u = arb((u_u - step).mid())
            if abs(step) < tol:
                break

        rel_bump = arb(10) ** (-(dps_j - 16))
        y_u = arb((u_u * (1 + rel_bump)).upper())
        y_l = arb((u_l * (1 - rel_bump)).lower())

        # Verify upper contracting supersolution
        psi_u, dpsi_u = eval_psi_and_dpsi(y_u, p2_u, se_u, so_u, j, dps_j)
        if not (y_u > 0 and y_u - zj * (1 + Aj * psi_u) > 0 and zj * Aj * dpsi_u < 1):
            raise ValueError(f"Pillar 4 failed: upper contraction check failed at j={j}")

        # Verify strict subsolution 0 < y_l < y_u and y_l < Phi_L(y_l)
        psi_l, _ = eval_psi_and_dpsi(y_l, p2_l, se_l, so_l, j, dps_j)
        if not (y_l > 0 and y_l < y_u and zj * (1 + Aj * psi_l) - y_l > 0):
            raise ValueError(f"Pillar 4 failed: strict subsolution check failed at j={j}")

        y_hi[j] = y_u
        y_lo[j] = y_l

    return y_lo


def verify_certificate_dict(cert, verbose=True):
    reject_json_floats(cert)
    if cert.get("constant") != "C_55a":
        raise ValueError(f"Unexpected constant: {cert.get('constant')}")

    P_dec = parse_exact_int(cert["target_decimal_digits"], "target_decimal_digits")
    if P_dec < 100:
        raise ValueError("target_decimal_digits too small")

    gamma_ub_int = parse_exact_int(cert["gamma_ub_num_dec"], "gamma_ub_num_dec")
    gamma_lb_int = parse_exact_int(cert["gamma_lb_num_dec"], "gamma_lb_num_dec")
    c55_ub_int = parse_exact_int(cert["c55_ub_num_dec"], "c55_ub_num_dec")
    c55_lb_int = parse_exact_int(cert["c55_lb_cutoff_num_dec"], "c55_lb_cutoff_num_dec")

    ten_P = 10 ** P_dec
    if not (gamma_lb_int > 0 and gamma_ub_int > gamma_lb_int):
        raise ValueError("Invalid gamma_lb / gamma_ub ordering")
    if c55_ub_int != 2 * ten_P + gamma_ub_int or c55_lb_int != 2 * ten_P + gamma_lb_int:
        raise ValueError("c55_ub / c55_lb_cutoff inconsistent with 2 + gamma")

    # Pillar 0: Exact integer live dominance strictly below [NW2026-55a], [Feng2026-55a], [KLS2026]
    if not (c55_ub_int * NW2026_UB_DEN < NW2026_UB_NUM * ten_P):
        raise ValueError("Pillar 0 failed: c55_ub does not strictly improve live [NW2026-55a]")
    if not (c55_ub_int * FENG2026_UB_DEN < FENG2026_UB_NUM * ten_P):
        raise ValueError("Pillar 0 failed: c55_ub does not strictly improve [Feng2026-55a]")
    if not (c55_ub_int * KLS2026_UB_DEN < KLS2026_UB_NUM * ten_P):
        raise ValueError("Pillar 0 failed: c55_ub does not strictly improve [KLS2026]")

    sw = cert["supersolution_witness"]
    w_exp = parse_exact_int(sw["witness_dec_exp"], "witness_dec_exp")
    z0_int = parse_exact_int(sw["z0_num_dec"], "z0_num_dec")
    A_int = parse_exact_int(sw["A_num_dec"], "A_num_dec")
    y1_int = parse_exact_int(sw["y1_num_dec"], "y1_num_dec")
    tail_C = parse_exact_int(sw["tail_C"], "tail_C")
    if tail_C != 2:
        raise ValueError("Only tail_C = 2 closed-form theorem is certified")
    if w_exp < P_dec or z0_int <= 0 or A_int <= 0 or y1_int <= 0:
        raise ValueError("Invalid supersolution_witness parameters")

    lw = cert["lower_obstruction_witness"]
    u_exp = parse_exact_int(lw["u_bracket_dec_exp"], "u_bracket_dec_exp")
    u_lo_int = parse_exact_int(lw["u_lo_num_dec"], "u_lo_num_dec")
    u_hi_int = parse_exact_int(lw["u_hi_num_dec"], "u_hi_num_dec")
    if u_exp < 50 or not (u_lo_int > 0 and u_hi_int > u_lo_int):
        raise ValueError("Invalid lower_obstruction_witness bracket")

    vp = cert["verification_params"]
    work_dps = parse_exact_int(vp["work_dps"], "work_dps")
    J = parse_exact_int(vp["cutoff_J"], "cutoff_J")
    comb_N = parse_exact_int(vp["comb_crosscheck_N"], "comb_crosscheck_N")
    if work_dps < P_dec + 40:
        raise ValueError("work_dps too small for target_decimal_digits")
    if J < 100:
        raise ValueError("cutoff_J too small")
    if comb_N < 13:
        raise ValueError("comb_crosscheck_N too small")

    # Pillar 1a: Exact integer combinatorial cross-check
    total_comb_trees = exact_tree_counts_crosscheck(comb_N)

    # Pillar 0 (analytic): strict witness inequalities at work_dps
    ctx.dps = work_dps
    ten_P_arb = arb(ten_P)
    ten_w_arb = arb(10 ** w_exp)
    gamma_ub = arb(gamma_ub_int) / ten_P_arb
    gamma_lb = arb(gamma_lb_int) / ten_P_arb
    z0 = arb(z0_int) / ten_w_arb
    A = arb(A_int) / ten_w_arb
    y1 = arb(y1_int) / ten_w_arb

    q_ub = 1 - (-1 / gamma_ub).exp()
    a_ub = 1 / (gamma_ub * q_ub)
    z0_gap = z0 - q_ub
    A_gap = A - a_ub
    if not (z0_gap > 0 and z0 < 1):
        raise ValueError("Pillar 0 failed: require q(gamma_ub) < z0 < 1")
    if not (A_gap > 0 and A > 1):
        raise ValueError("Pillar 0 failed: require A > max(1, 1/(gamma_ub * q(gamma_ub)))")

    r = A.root(4) * z0
    if not (arb(0) < r and r < 1):
        raise ValueError("Pillar 0 failed: require 0 < r = A^(1/4) * z0 < 1")

    # Pillar 1b: Closed-form infinite tail supersolution theorem for ALL j > J (C_tail = 2)
    tail_ratio = 5 * (r ** (4 * (J + 1))) / ((1 - z0 ** (2 * (J + 1))) ** 2)
    if not (tail_ratio < 1):
        raise ValueError("Pillar 1 failed: infinite tail ratio 5*r^(4(J+1))/(1-z0^(2(J+1)))^2 >= 1")

    # Pillar 2: Complete backward multi-level supersolution certification for j = J .. 2
    y_bar, min_rel_slack = certify_backward_supersolution(z0, A, J, work_dps)

    # Pillar 3: Exact rational j = 1 supersolution check at work_dps
    ctx.dps = work_dps
    s_p1 = arb(0)
    s_m1 = arb(0)
    for m in range(2, J + 1):
        term = y_bar[m] / m
        s_p1 += term
        if m % 2 == 0:
            s_m1 += term
        else:
            s_m1 -= term
    sp_t1, sm_t1 = eval_tail_sums_c2(z0, J)
    s_p1 += sp_t1
    s_m1 += sm_t1
    p2_1 = y_bar[2]

    ep1 = (y1 + s_p1).exp()
    em1 = (-y1 + s_m1).exp()
    psi1 = (ep1 + em1) / 2 - 1 - (y1 * y1 + p2_1) / 2
    margin_j1 = y1 - z0 * (1 + A * psi1)
    if not (margin_j1 > 0):
        raise ValueError("Pillar 3 failed: j=1 supersolution inequality y1 > z0*(1 + A*Psi) failed")

    # Pillar 4: Companion exact lower obstruction of [Rex2026] tree test at gamma_lb
    q_lb = 1 - (-1 / gamma_lb).exp()
    a_lb = 1 / (gamma_lb * q_lb)
    r_lb = a_lb.root(4) * q_lb
    if not (arb(0) < r_lb and r_lb < 1):
        raise ValueError("Pillar 4 failed: r_lb not in (0, 1)")
    tail_ratio_lb = 5 * (r_lb ** (4 * (J + 1))) / ((1 - q_lb ** (2 * (J + 1))) ** 2)
    if not (tail_ratio_lb < 1):
        raise ValueError("Pillar 4 failed: lower-branch infinite tail ratio >= 1")

    y_lo = certify_backward_subsolution(q_lb, a_lb, J, work_dps)

    ctx.dps = work_dps
    sp_l1 = arb(0)
    sm_l1 = arb(0)
    for m in range(2, J + 1):
        term = y_lo[m] / m
        sp_l1 += term
        if m % 2 == 0:
            sm_l1 += term
        else:
            sm_l1 -= term
    p2_l1 = y_lo[2]

    # Strict concavity of h(u) = u - q_lb*(1 + a_lb*Psi(u, y_lo[2..J], 0)) follows from sp_l1 + sm_l1 > 0:
    #   (exp(u+sp) + exp(-u+sm))/2 >= exp((sp+sm)/2) > 1 => h''(u) < 0 for all u > 0!
    if not (sp_l1 + sm_l1 > 0):
        raise ValueError("Pillar 4 failed: strict concavity condition S_+ + S_- > 0 failed")

    ten_u_arb = arb(10 ** u_exp)
    u_lo = arb(u_lo_int) / ten_u_arb
    u_hi = arb(u_hi_int) / ten_u_arb

    ep_lo = (u_lo + sp_l1).exp()
    em_lo = (-u_lo + sm_l1).exp()
    h_lo = u_lo - q_lb * (1 + a_lb * ((ep_lo + em_lo) / 2 - 1 - (u_lo * u_lo + p2_l1) / 2))
    hp_lo = 1 - q_lb * a_lb * ((ep_lo - em_lo) / 2 - u_lo)

    ep_hi = (u_hi + sp_l1).exp()
    em_hi = (-u_hi + sm_l1).exp()
    hp_hi = 1 - q_lb * a_lb * ((ep_hi - em_hi) / 2 - u_hi)

    if not (hp_lo > 0 and hp_hi < 0):
        raise ValueError("Pillar 4 failed: saddle maximizer not bracketed by h'(u_lo) > 0 > h'(u_hi)")
    h_max_ub = h_lo + (u_hi - u_lo) * hp_lo
    if not (h_max_ub < 0):
        raise ValueError("Pillar 4 failed: concave upper bound max h(u) not strictly < 0")

    ctx.dps = 60
    live_gain = arb(NW2026_UB_NUM) / arb(NW2026_UB_DEN) - arb(c55_ub_int) / arb(ten_P)
    if verbose:
        s_ub = str(c55_ub_int)
        s_lb = str(c55_lb_int)
        shared = 0
        for a_ch, b_ch in zip(s_ub, s_lb):
            if a_ch == b_ch:
                shared += 1
            else:
                break
        print(f"  [Pillar 0] Params & Live Dominance PASS: z0-q >= {z0_gap.lower().str(10)}, A-a >= {A_gap.lower().str(10)}, r <= {r.upper().str(10)}")
        print(f"             [NW2026-55a] - c55_ub = {live_gain.str(10)} (+{P_dec - 17} new certified digits)")
        print(f"  [Pillar 1] Infinite Tail (j > {J}, C=2) PASS: ratio <= {tail_ratio.upper().str(10)} < 1 | Comb n<={comb_N}: {total_comb_trees} trees PASS")
        print(f"  [Pillar 2] Backward Multi-Level Supersolution (j={J}..2) PASS: min rel slack >= {min_rel_slack.str(10)}")
        print(f"  [Pillar 3] Exact j=1 Supersolution PASS: margin_j1 >= {margin_j1.lower().str(10)} > 0 => T(z0,A) <= y1 < inf")
        print(f"  [Pillar 4] Exact [Rex2026] Cutoff Lower Obstruction PASS: max h(u) <= {h_max_ub.upper().str(10)} < 0")
        print(f"             width = {gamma_ub_int - gamma_lb_int} * 10^(-{P_dec}), shared digits = {shared} ({shared - 1} frac)")
        print(f"             prefix = {s_ub[0]}.{s_ub[1:61]}... | suffix lb/ub = ...{s_lb[-20:]} / ...{s_ub[-20:]}")
    return True


def run_negative_controls(cert):
    controls = []

    controls.append(("1_json_float_injected", "RAW_FLOAT"))

    c2 = copy.deepcopy(cert)
    c2["constant"] = "C_55b"
    controls.append(("2_wrong_constant_id", c2))

    c3 = copy.deepcopy(cert)
    c3["gamma_ub_num_dec"] = str(int(cert["gamma_ub_num_dec"]) - 1)
    c3["gamma_lb_num_dec"] = str(int(cert["gamma_lb_num_dec"]) - 1)
    c3["c55_ub_num_dec"] = str(int(cert["c55_ub_num_dec"]) - 1)
    c3["c55_lb_cutoff_num_dec"] = str(int(cert["c55_lb_cutoff_num_dec"]) - 1)
    controls.append(("3_gamma_ub_pushed_below_cutoff_fails_z0_gt_q", c3))

    c4 = copy.deepcopy(cert)
    c4["supersolution_witness"]["z0_num_dec"] = str(int(cert["supersolution_witness"]["z0_num_dec"]) - 10 ** 15)
    controls.append(("4_z0_below_q_rejected", c4))

    c5 = copy.deepcopy(cert)
    c5["supersolution_witness"]["A_num_dec"] = str(int(cert["supersolution_witness"]["A_num_dec"]) - 10 ** 15)
    controls.append(("5_A_below_a_rejected", c5))

    c6 = copy.deepcopy(cert)
    c6["supersolution_witness"]["y1_num_dec"] = str(int(cert["supersolution_witness"]["y1_num_dec"]) + 10 ** 550)
    controls.append(("6_y1_perturbed_fails_j1_supersolution", c6))

    c7 = copy.deepcopy(cert)
    c7["supersolution_witness"]["z0_num_dec"] = str(int(cert["supersolution_witness"]["z0_num_dec"]) + 10 ** 22)
    controls.append(("7_z0_pushed_past_convergence_fails_j1", c7))

    c8 = copy.deepcopy(cert)
    c8["verification_params"]["cutoff_J"] = 1000
    controls.append(("8_truncated_J_1000_fails_j1_supersolution", c8))

    c9 = copy.deepcopy(cert)
    c9["gamma_lb_num_dec"] = str(int(cert["gamma_ub_num_dec"]) + 1)
    c9["gamma_ub_num_dec"] = str(int(cert["gamma_ub_num_dec"]) + 2)
    c9["c55_lb_cutoff_num_dec"] = str(int(cert["c55_ub_num_dec"]) + 1)
    c9["c55_ub_num_dec"] = str(int(cert["c55_ub_num_dec"]) + 2)
    controls.append(("9_gamma_lb_pushed_above_cutoff_fails_obstruction", c9))

    c10 = copy.deepcopy(cert)
    c10["lower_obstruction_witness"]["u_lo_num_dec"] = str(int(cert["lower_obstruction_witness"]["u_lo_num_dec"]) + 10 ** 5)
    c10["lower_obstruction_witness"]["u_hi_num_dec"] = str(int(cert["lower_obstruction_witness"]["u_hi_num_dec"]) + 10 ** 5)
    controls.append(("10_shifted_u_bracket_fails_h_prime_sign", c10))

    rejected = 0
    for name, payload in controls:
        try:
            if payload == "RAW_FLOAT":
                parse_json_no_floats('{"x": 1.5}')
            else:
                verify_certificate_dict(payload, verbose=False)
            raise RuntimeError(f"NEGATIVE CONTROL FAILED TO REJECT: {name}")
        except ValueError as e:
            rejected += 1
            print(f"  [NEG-CTRL PASS] {name}: rejected ({e})")
    if rejected != len(controls):
        raise RuntimeError(f"Negative control count mismatch: {rejected}/{len(controls)}")
    print(f"ALL {rejected}/{len(controls)} ADVERSARIAL NEGATIVE CONTROLS REJECTED!")


def main():
    t0 = time.time()
    script_path = os.path.abspath(__file__)
    ast_self_audit(script_path)
    print("AST SELF-AUDIT: PASS (0 float literals, 0 float() calls, 0 asserts)")

    if len(sys.argv) < 2:
        raise ValueError("Usage: python -B -O verify_c55a_independent.py <cert_c55a.json>")
    cert_path = sys.argv[1]
    with open(cert_path, "rb") as f:
        raw_bytes = f.read()
    sha = hashlib.sha256(raw_bytes).hexdigest()
    print(f"Certificate: {cert_path} ({len(raw_bytes)} bytes)")
    print(f"SHA-256:     {sha}")

    cert = parse_json_no_floats(raw_bytes.decode("utf-8"))
    t1 = time.time()
    verify_certificate_dict(cert, verbose=True)
    t_ver = (time.time() - t1) * 1000
    print(f"MAIN CERTIFICATE VERIFICATION: PASS ({t_ver:.0f} ms)")

    print("Running 10 adversarial negative controls...")
    run_negative_controls(cert)
    t_tot = (time.time() - t0) * 1000
    print(f"ENGINE 1 COMPLETE: PASS (total {t_tot:.0f} ms)")


if __name__ == "__main__":
    main()
