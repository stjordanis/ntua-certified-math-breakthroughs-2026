"""
Wave-18 Hostile Referee #10B — Zero-Shared-Code Independent Verifier for WR-4:
C_30a (Stanley-Wilf limit of Av(1324)) Lower Bound >= 26817/2500 = 10.726800.

Checks ONLY c30a_lb_cert.json from scratch (zero floats, zero asserts):
  - Strict JSON schema (no floats, no duplicate keys)
  - Exact rational leaf-insertion & Harris inequalities ([Gu2026] Sec 10-11):
      Phi(z) > mu1, Phi(z*mu1) > theta, t0 = z*theta = q(1-q), v*q < 1, z*theta^2 < v^{-2}(1-v^{-2})
  - Exact enumeration of ALL 6,918 plane forests of size |L| <= 9 (Catalan counts 1..4862),
    computing W_L(s_k) / W_L(v) via exact 256-bit outward Taylor-jet intervals + exact Fraction
    tie-breaking whenever an interval straddles B_cert[m][k]
  - Exact verification of all 1,360 10-point moment-LP duals (m=0..135, k=0..9) for ALL j >= 0 to inf
    (j = 0..180 pointwise + monotone-decreasing upper envelope for j > 180)
  - Exact inductive closure mu[m1][k] * B_cert[m2][k] <= B_cert[m][k] for m = 10..135
  - Airtight homogeneous tail contraction for ALL m > 135 to inf (all 4 split cases A/B/C/D +
    self-consistent denominator lower bound 1 + c*(1 - K_env * w_r) + j -> inf tail check)
  - 12-exponential SIGNED log-series contradiction ([Gu2026] Prop 14.4 / Prop 8.2):
      verifies ALL density hypotheses (h_rho > 0, 0 < s0* < 1/3, H* < (729/589)^2, disc > 0) for all 12 p_j,
      pointwise log(1+c(1-b_m)) > gamma0 - sum c_j lam_j^m for m = 0..599,
      single-point infinite-tail domination at M_tail = 600 for all m >= 600,
      and final contradiction margin alpha - sum c_j ell_j > 0 in 256-bit outward intervals!
"""

import sys
from fractions import Fraction
from pathlib import Path

from ref10b_iv import (
    IV,
    VerificationError,
    iv_log,
    load_strict_json,
    parse_exact_frac,
    require,
)


def _jet_mul_iv(a: list[IV], b: list[IV], max_deg: int, prec: int) -> list[IV]:
    zero = IV.from_int(0, prec)
    out = [zero] * (max_deg + 1)
    la = min(len(a), max_deg + 1)
    lb = min(len(b), max_deg + 1)
    for i in range(la):
        ai = a[i]
        limit = min(lb, max_deg + 1 - i)
        for j in range(limit):
            out[i + j] = out[i + j] + ai * b[j]
    return out


def _jet_mul_frac(a: list[Fraction], b: list[Fraction], max_deg: int) -> list[Fraction]:
    out = [Fraction(0, 1)] * (max_deg + 1)
    la = min(len(a), max_deg + 1)
    lb = min(len(b), max_deg + 1)
    for i in range(la):
        ai = a[i]
        if ai == 0:
            continue
        limit = min(lb, max_deg + 1 - i)
        for j in range(limit):
            out[i + j] += ai * b[j]
    return out


def _eval_forest_exact_frac(
    tree_idx: tuple[int, int, int],
    forest_shapes: list[list[tuple[int, int] | None]],
    q: Fraction,
    r: Fraction,
    pts_eval: list[Fraction],
    B_pts: list[Fraction],
    B_r_jet: list[Fraction],
    memo: dict,
) -> tuple[list[Fraction], list[Fraction]]:
    """Exact Fraction fallback for a specific forest (size, idx, needed_jet_deg)."""
    sz, idx, deg = tree_idx
    key = (sz, idx, deg)
    if key in memo:
        return memo[key]
    if sz == 0:
        vals = [Fraction(1, 1)] * len(pts_eval)
        jet = [Fraction(1, 1)] + [Fraction(0, 1)] * deg
        memo[key] = (vals, jet)
        return vals, jet
    shape = forest_shapes[sz][idx]
    require(shape is not None, "Missing forest shape")
    (s1, i1), (s2, i2) = shape
    v1, j1 = _eval_forest_exact_frac((s1, i1, deg + 1), forest_shapes, q, r, pts_eval, B_pts, B_r_jet, memo)
    v2, j2 = _eval_forest_exact_frac((s2, i2, deg), forest_shapes, q, r, pts_eval, B_pts, B_r_jet, memo)
    # Apply R to (v1, j1):
    # At s != r: (R F)(s) = B(s) * (F(s) + (r-1)*s*(F(s) - F(r))/(s - r))
    # Jet at r: F(s) + (r-1)*(r + u)*((F(s)-F(r))/u) where u = s - r
    f_r = j1[0]
    r_m1 = r - 1
    rv1 = []
    for k_idx, s_val in enumerate(pts_eval):
        if s_val == r:
            rv1.append(B_pts[k_idx] * (f_r + r_m1 * r * j1[1]))
        else:
            rv1.append(B_pts[k_idx] * (v1[k_idx] + r_m1 * s_val * (v1[k_idx] - f_r) / (s_val - r)))
    # Build inner jet of degree deg: g[d] = j1[d] + (r-1)*(r*j1[d+1] + (j1[d] if d>=1 else 0))
    inner_jet = []
    for d in range(deg + 1):
        val = j1[d] + r_m1 * r * j1[d + 1]
        if d >= 1:
            val += r_m1 * j1[d]
        inner_jet.append(val)
    rj1 = _jet_mul_frac(B_r_jet, inner_jet, deg)
    # Multiply (R W_{L1}) * W_{L2}
    out_v = [rv1[k_idx] * v2[k_idx] for k_idx in range(len(pts_eval))]
    out_j = _jet_mul_frac(rj1, j2, deg)
    memo[key] = (out_v, out_j)
    return out_v, out_j


def verify_c30a_lb(cert_path: Path, prec: int = 256) -> dict:
    data = load_strict_json(cert_path)
    require(isinstance(data, dict), "Top-level JSON must be object")
    require(data.get("constant") == "C_30a", "constant must be C_30a")
    require(data.get("side") == "LB", "side must be LB")

    claimed_lb = parse_exact_frac(data["claimed_lb"], "claimed_lb")
    require(claimed_lb > Fraction(21451, 2000), "claimed_lb does not strictly beat live [Kaw2026-30a] 21451/2000")

    P = data["parameters"]
    z = parse_exact_frac(P["z"], "z")
    mu1 = parse_exact_frac(P["mu1"], "mu1")
    q = parse_exact_frac(P["q"], "q")
    t0 = parse_exact_frac(P["t0"], "t0")
    theta = parse_exact_frac(P["theta"], "theta")
    v = parse_exact_frac(P["v"], "v")
    m_exact = P["m_exact"]
    M_cert = P["M_cert"]
    J_check = P["J_check"]
    M_tail = P["M_tail_check"]
    s_pts = [parse_exact_frac(x, f"s_pts[{i}]") for i, x in enumerate(P["s_pts"])]
    idx_r = P["idx_r"]
    K_pts = len(s_pts)

    require(z * claimed_lb == Fraction(1, 1), "z != 1 / claimed_lb")
    require(isinstance(m_exact, int) and m_exact >= 1, "m_exact must be >= 1")
    require(isinstance(M_cert, int) and M_cert > m_exact, "M_cert must be > m_exact")
    require(isinstance(J_check, int) and J_check >= 20, "J_check must be >= 20")
    require(isinstance(M_tail, int) and M_tail > M_cert, "M_tail_check must be > M_cert")
    require(K_pts >= 2 and 0 <= idx_r < K_pts, "Invalid s_pts / idx_r")

    # =========================================================================
    # 1. Exact rational leaf-insertion & Harris inequalities ([Gu2026] Sec 10-11)
    # =========================================================================
    require(Fraction(0, 1) < z < Fraction(1, 4), "z must lie in (0, 1/4)")
    require(mu1 > 1 and (1 - Fraction(1, 1) / mu1) <= Fraction(1, 2), "mu1 out of (1, 2]")
    require(z > (1 - Fraction(1, 1) / mu1) / mu1, "Phi(z) > mu1 FAILED")
    require(z * mu1 <= Fraction(1, 4), "z * mu1 > 1/4")
    require(theta > 1 and (1 - Fraction(1, 1) / theta) <= Fraction(1, 2), "theta out of (1, 2]")
    require(z * mu1 > (1 - Fraction(1, 1) / theta) / theta, "Phi(z * mu1) > theta FAILED")
    require(Fraction(0, 1) < q < Fraction(1, 2), "q must lie in (0, 1/2)")
    require(t0 == z * theta, "t0 != z * theta")
    require(t0 == q * (1 - q), "t0 != q * (1 - q)")
    r = Fraction(1, 1) / (1 - q)
    require(s_pts[idx_r] == r, "s_pts[idx_r] != r = 1/(1-q)")
    require(s_pts[0] >= 0, "s_pts[0] < 0")
    for i in range(K_pts - 1):
        require(s_pts[i] < s_pts[i + 1], f"s_pts not strictly increasing at {i}")
    require(s_pts[-1] < v, "s_pts[-1] >= v")
    require(v * q < Fraction(1, 1), "v * q >= 1 (M_v series diverges)")
    inv_v2 = Fraction(1, 1) / (v * v)
    require(inv_v2 < Fraction(1, 2), "v^{-2} >= 1/2")
    require(z * theta * theta < inv_v2 * (1 - inv_v2), "Harris condition z*theta^2 < v^{-2}(1-v^{-2}) FAILED")

    # Derived exact rational constants
    Bv = Fraction(1, 1) / (1 - q * v)
    B_s = [Fraction(1, 1) / (1 - q * s) for s in s_pts]
    beta = [bs / Bv for bs in B_s]
    a_pts = [s / v for s in s_pts]
    a_r = a_pts[idx_r]
    c_val = (r - 1) / (1 - a_r)

    # Parse B_cert and step_certs
    B_raw = data["B_cert"]
    SC_raw = data["step_certs"]
    require(isinstance(B_raw, list) and len(B_raw) == M_cert + 1, "B_cert length mismatch")
    require(isinstance(SC_raw, list) and len(SC_raw) == M_cert + 1, "step_certs length mismatch")
    B_cert: list[list[Fraction]] = []
    for m in range(M_cert + 1):
        row = B_raw[m]
        require(isinstance(row, list) and len(row) == K_pts, f"B_cert[{m}] length mismatch")
        f_row = [parse_exact_frac(x, f"B_cert[{m}][{k}]") for k, x in enumerate(row)]
        for k, val in enumerate(f_row):
            require(Fraction(0, 1) < val <= Fraction(1, 1), f"B_cert[{m}][{k}] out of (0, 1]")
        B_cert.append(f_row)

    # =========================================================================
    # 2. Exact plane-forest enumeration for ALL |L| <= m_exact (6,918 forests!)
    # =========================================================================
    pts_eval = s_pts + [v]
    B_pts = B_s + [Bv]
    pts_eval_iv = [IV.from_frac(x, prec) for x in pts_eval]
    B_pts_iv = [IV.from_frac(x, prec) for x in B_pts]
    r_iv = IV.from_frac(r, prec)
    r_m1_iv = IV.from_frac(r - 1, prec)
    r_m1_r_iv = IV.from_frac((r - 1) * r, prec)
    inv_s_minus_r_iv = [
        None if s_val == r else IV.from_frac(Fraction(1, 1) / (s_val - r), prec)
        for s_val in pts_eval
    ]
    # Taylor jet of B(s) = 1/(1 - q s) at s = r: B(r) * sum (q * B(r))^d * (s - r)^d
    Br = B_s[idx_r]
    qBr = q * Br
    B_r_jet_frac = [Br * (qBr ** d) for d in range(m_exact + 1)]
    B_r_jet_iv = [IV.from_frac(x, prec) for x in B_r_jet_frac]

    # Store per-size list of (vals_iv, jet_iv) AND structural shapes for exact Fraction fallback
    forest_vals: list[list[list[IV]]] = [[] for _ in range(m_exact + 1)]
    forest_jets: list[list[list[IV]]] = [[] for _ in range(m_exact + 1)]
    forest_shapes: list[list[tuple[tuple[int, int], tuple[int, int]] | None]] = [[] for _ in range(m_exact + 1)]

    # Size 0: empty forest, W_empty(s) = 1
    one_iv = IV.from_int(1, prec)
    zero_iv = IV.from_int(0, prec)
    forest_vals[0].append([one_iv] * (K_pts + 1))
    forest_jets[0].append([one_iv] + [zero_iv] * m_exact)
    forest_shapes[0].append(None)

    # Check m = 0 against B_cert[0]
    for k in range(K_pts):
        require(Fraction(1, 1) <= B_cert[0][k], f"B_cert[0][{k}] < 1")

    # Precompute R(W_L) for each size s1 < m_exact once all forests of size s1 are built
    R_vals: list[list[list[IV]]] = [[] for _ in range(m_exact)]
    R_jets: list[list[list[IV]]] = [[] for _ in range(m_exact)]

    def compute_R_level(sz: int) -> None:
        out_deg = m_exact - sz - 1
        for idx_f in range(len(forest_vals[sz])):
            v_arr = forest_vals[sz][idx_f]
            j_arr = forest_jets[sz][idx_f]
            f_r = j_arr[0]
            rv = []
            for k_idx in range(K_pts + 1):
                if k_idx == idx_r:
                    rv.append(B_pts_iv[k_idx] * (f_r + r_m1_r_iv * j_arr[1]))
                else:
                    inv_sr = inv_s_minus_r_iv[k_idx]
                    rv.append(B_pts_iv[k_idx] * (v_arr[k_idx] + r_m1_iv * pts_eval_iv[k_idx] * (v_arr[k_idx] - f_r) * inv_sr))
            inner = []
            for d in range(out_deg + 1):
                val = j_arr[d] + r_m1_r_iv * j_arr[d + 1]
                if d >= 1:
                    val = val + r_m1_iv * j_arr[d]
                inner.append(val)
            rj = _jet_mul_iv(B_r_jet_iv, inner, out_deg, prec)
            R_vals[sz].append(rv)
            R_jets[sz].append(rj)

    exact_fallback_checks = 0
    exact_memo: dict = {}
    catalan_expected = [1, 1, 2, 5, 14, 42, 132, 429, 1430, 4862]

    for sz in range(1, m_exact + 1):
        compute_R_level(sz - 1)
        need_deg = m_exact - sz
        for s1 in range(sz):
            s2 = sz - 1 - s1
            rv1_list = R_vals[s1]
            rj1_list = R_jets[s1]
            v2_list = forest_vals[s2]
            j2_list = forest_jets[s2]
            for i1 in range(len(rv1_list)):
                rv1 = rv1_list[i1]
                rj1 = rj1_list[i1]
                for i2 in range(len(v2_list)):
                    v2 = v2_list[i2]
                    j2 = j2_list[i2]
                    out_v = [rv1[k_idx] * v2[k_idx] for k_idx in range(K_pts + 1)]
                    out_j = _jet_mul_iv(rj1, j2, need_deg, prec) if need_deg > 0 else [out_v[idx_r]]
                    f_idx = len(forest_vals[sz])
                    forest_vals[sz].append(out_v)
                    forest_jets[sz].append(out_j)
                    forest_shapes[sz].append(((s1, i1), (s2, i2)))

                    # Verify W_L(s_k) / W_L(v) <= B_cert[sz][k] for all k = 0..K_pts-1!
                    wv = out_v[K_pts]
                    require(wv.gt_zero(), f"Non-positive W_L(v) at sz={sz}, idx={f_idx}")
                    for k in range(K_pts):
                        yk_iv = out_v[k] / wv
                        if yk_iv.le_frac(B_cert[sz][k]):
                            continue
                        if yk_iv.gt_frac(B_cert[sz][k]):
                            raise VerificationError(
                                f"Exact forest violation at |L|={sz}, idx={f_idx}, k={k}: Y_k > B_cert"
                            )
                        # Straddling interval: decide with 100% exact Fraction arithmetic!
                        ex_v, _ = _eval_forest_exact_frac(
                            (sz, f_idx, 0), forest_shapes, q, r, pts_eval, B_pts, B_r_jet_frac, exact_memo
                        )
                        require(
                            ex_v[k] / ex_v[K_pts] <= B_cert[sz][k],
                            f"Exact Fraction forest violation at |L|={sz}, idx={f_idx}, k={k}",
                        )
                        exact_fallback_checks += 1

    forest_counts = [len(forest_vals[sz]) for sz in range(m_exact + 1)]
    if m_exact == 9:
        require(forest_counts == catalan_expected, f"Forest counts {forest_counts} != Catalan {catalan_expected}")
    total_forests = sum(forest_counts)

    # =========================================================================
    # 3. Verify all 1,360 moment-LP duals (m=0..M_cert, k=0..K_pts-1) for ALL j >= 0
    # =========================================================================
    # Precompute a_pts[i]^j and beta[k]*phi_k(j) for j = 0..J_check in 256-bit outward IV
    a_pows_iv = [[one_iv] for _ in range(K_pts)]
    a_iv = [IV.from_frac(x, prec) for x in a_pts]
    for i in range(K_pts):
        for j in range(1, J_check + 1):
            a_pows_iv[i].append(a_pows_iv[i][-1] * a_iv[i])

    # Precompute exact beta[k] * phi_k(j) in IV (with exact Fraction helper for fallback)
    def beta_phi_frac(k: int, j: int) -> Fraction:
        if k == idx_r:
            return beta[k] * (a_r ** j) * (1 + j * (r - 1))
        ak = a_pts[k]
        if ak == 0:
            return beta[k] if j == 0 else Fraction(0, 1)
        return beta[k] * ((ak ** j) + (r - 1) * ak * ((ak ** j) - (a_r ** j)) / (ak - a_r))

    beta_iv = [IV.from_frac(x, prec) for x in beta]
    bphi_iv: list[list[IV]] = []
    for k in range(K_pts):
        row_bp = []
        if k == idx_r:
            for j in range(J_check + 1):
                row_bp.append(beta_iv[k] * a_pows_iv[idx_r][j] * (one_iv + r_m1_iv.mul_int(j)))
        elif a_pts[k] == 0:
            row_bp.append(beta_iv[k])
            for j in range(1, J_check + 1):
                row_bp.append(zero_iv)
        else:
            coef_iv = IV.from_frac((r - 1) * a_pts[k] / (a_pts[k] - a_r), prec)
            for j in range(J_check + 1):
                row_bp.append(beta_iv[k] * (a_pows_iv[k][j] + coef_iv * (a_pows_iv[k][j] - a_pows_iv[idx_r][j])))
        bphi_iv.append(row_bp)

    # Check monotone ratio condition for k = idx_r at j = J_check:
    # (1 + (J+1)(r-1)) / (1 + J(r-1)) * a_r < 1
    require(
        (1 + (J_check + 1) * (r - 1)) * a_r < (1 + J_check * (r - 1)),
        "k=idx_r tail monotonicity failed at J_check",
    )

    c_iv = IV.from_frac(c_val, prec)
    mu_table: list[list[Fraction]] = []
    dual_exact_fallbacks = 0

    for m in range(M_cert + 1):
        sc_row = SC_raw[m]
        require(isinstance(sc_row, list) and len(sc_row) == K_pts, f"step_certs[{m}] length mismatch")
        mu_row = []
        for k in range(K_pts):
            sc = sc_row[k]
            mu = parse_exact_frac(sc["mu"], f"step_certs[{m}][{k}].mu")
            lam_raw = sc["lam"]
            require(isinstance(lam_raw, list) and len(lam_raw) == K_pts + 1, f"lam length mismatch at ({m},{k})")
            lam = [parse_exact_frac(x, f"lam[{m}][{k}][{i}]") for i, x in enumerate(lam_raw)]
            require(mu > 0, f"Non-positive mu at ({m},{k})")
            for i, lv in enumerate(lam):
                require(lv >= 0, f"Negative dual multiplier lam[{i}] at ({m},{k})")

            # (a) Exact objective bound: lam[0] + sum lam[i+1]*B_cert[m][i] <= mu * (1 + c)
            obj_lhs = lam[0] + sum((lam[i + 1] * B_cert[m][i] for i in range(K_pts)), Fraction(0, 1))
            obj_rhs = mu * (1 + c_val)
            require(obj_lhs <= obj_rhs, f"Moment-LP objective bound FAILED at m={m}, k={k}")

            # (b) Pointwise check j = 0..J_check in outward IV (exact Fraction fallback if straddling)
            lam_iv = [IV.from_frac(x, prec) for x in lam]
            mu_c_iv = IV.from_frac(mu * c_val, prec)
            nz_lam = [(i, lam_iv[i + 1]) for i in range(K_pts) if lam[i + 1] != 0]
            lam0_iv = lam_iv[0]
            bp_k = bphi_iv[k]
            ar_pows = a_pows_iv[idx_r]
            for j in range(J_check + 1):
                lhs_iv = bp_k[j] + mu_c_iv * ar_pows[j]
                rhs_iv = lam0_iv
                for i, li in nz_lam:
                    rhs_iv = rhs_iv + li * a_pows_iv[i][j]
                if lhs_iv.hi <= rhs_iv.lo:
                    continue
                if lhs_iv.lo > rhs_iv.hi:
                    raise VerificationError(f"Moment-LP pointwise bound FAILED at m={m}, k={k}, j={j}")
                # Exact Fraction fallback
                lhs_f = beta_phi_frac(k, j) + mu * c_val * (a_r ** j)
                rhs_f = lam[0] + sum((lam[i + 1] * (a_pts[i] ** j) for i in range(K_pts)), Fraction(0, 1))
                require(lhs_f <= rhs_f, f"Moment-LP exact pointwise bound FAILED at m={m}, k={k}, j={j}")
                dual_exact_fallbacks += 1

            # (c) Infinite-tail check for ALL j > J_check (strictly decreasing upper envelope <= lam[0])
            require(lam[0] > 0, f"lam[0] == 0 at ({m},{k}) prevents constant tail domination")
            if k == 0 and a_pts[0] == 0:
                env_iv = mu_c_iv * ar_pows[J_check]
            elif k == idx_r:
                env_iv = (beta_iv[k] * (one_iv + r_m1_iv.mul_int(J_check)) + mu_c_iv) * ar_pows[J_check]
            elif a_pts[k] > a_r:
                c_pos = IV.from_frac(beta[k] * (1 + (r - 1) * a_pts[k] / (a_pts[k] - a_r)), prec)
                env_iv = c_pos * a_pows_iv[k][J_check] + mu_c_iv * ar_pows[J_check]
            else:
                c_ar = IV.from_frac(beta[k] * (r - 1) * a_pts[k] / (a_r - a_pts[k]) + mu * c_val, prec)
                env_iv = c_ar * ar_pows[J_check] + beta_iv[k] * a_pows_iv[k][J_check]
            require(env_iv.le_frac(lam[0]), f"Moment-LP infinite tail j > {J_check} FAILED at m={m}, k={k}")

            mu_row.append(mu)
        mu_table.append(mu_row)

    # =========================================================================
    # 4. Exact inductive closure for m = m_exact+1 .. M_cert
    # =========================================================================
    for m in range(m_exact + 1, M_cert + 1):
        for m1 in range(m):
            m2 = m - 1 - m1
            mu_m1 = mu_table[m1]
            B_m2 = B_cert[m2]
            B_m = B_cert[m]
            for k in range(K_pts):
                require(
                    mu_m1[k] * B_m2[k] <= B_m[k],
                    f"Inductive closure FAILED at m={m} (m1={m1}, m2={m2}), k={k}",
                )

    # =========================================================================
    # 5. Airtight homogeneous tail contraction for ALL m > M_cert to infinity
    # =========================================================================
    TC = data["tail_contraction"]
    rho_tail = parse_exact_frac(TC["rho_tail"], "rho_tail")
    w_vec = [parse_exact_frac(x, f"w[{k}]") for k, x in enumerate(TC["w"])]
    alpha_mat = [
        [parse_exact_frac(x, f"alpha[{k}][{i}]") for i, x in enumerate(row)]
        for k, row in enumerate(TC["alpha"])
    ]
    require(Fraction(0, 1) < rho_tail < Fraction(1, 1), "rho_tail must lie in (0, 1)")
    require(len(w_vec) == K_pts and all(wk > 0 for wk in w_vec), "w must be positive length K_pts")
    require(len(alpha_mat) == K_pts and all(len(row) == K_pts for row in alpha_mat), "alpha shape mismatch")
    for k in range(K_pts):
        for i in range(K_pts):
            require(alpha_mat[k][i] >= 0, f"Negative alpha[{k}][{i}]")

    # (a) Verify pointwise beta_k * phi_k(j) <= sum_i alpha[k][i] * a_i^j for ALL j >= 0
    for k in range(K_pts):
        alpha_k_iv = [IV.from_frac(x, prec) for x in alpha_mat[k]]
        nz_a = [(i, alpha_k_iv[i]) for i in range(K_pts) if alpha_mat[k][i] != 0]
        bp_k = bphi_iv[k]
        for j in range(J_check + 1):
            lhs_iv = bp_k[j]
            rhs_iv = zero_iv
            for i, ai in nz_a:
                rhs_iv = rhs_iv + ai * a_pows_iv[i][j]
            if lhs_iv.hi <= rhs_iv.lo:
                continue
            if lhs_iv.lo > rhs_iv.hi:
                raise VerificationError(f"Tail contraction pointwise bound FAILED at k={k}, j={j}")
            lhs_f = beta_phi_frac(k, j)
            rhs_f = sum((alpha_mat[k][i] * (a_pts[i] ** j) for i in range(K_pts)), Fraction(0, 1))
            require(lhs_f <= rhs_f, f"Tail contraction exact pointwise FAILED at k={k}, j={j}")

        # Infinite tail j > J_check: divide by a_{K-1}^j and compare against alpha[k][K-1] > 0!
        a_max = a_pts[-1]
        require(alpha_mat[k][-1] > 0, f"alpha[{k}][-1] must be > 0 for infinite j tail")
        if k == K_pts - 1:
            # Since a_max > a_r, beta_k * phi_k(j) < beta_k * (1 + (r-1)*a_max/(a_max - a_r)) * a_max^j for ALL j >= 0!
            require(a_max > a_r, "Expected a_max > a_r")
            lim_coef = beta[k] * (1 + (r - 1) * a_max / (a_max - a_r))
            require(lim_coef <= alpha_mat[k][-1], f"k={k} exact asymptotic coefficient > alpha[k][-1]")
        elif k == 0 and a_pts[0] == 0:
            pass  # beta_0 * phi_0(j) == 0 for all j >= 1!
        elif k == idx_r:
            rat = a_r / a_max
            require((1 + (J_check + 1) * (r - 1)) * rat < (1 + J_check * (r - 1)), "k=idx_r ratio not decreasing")
            env_iv = beta_iv[k] * (one_iv + r_m1_iv.mul_int(J_check)) * IV.from_frac(rat, prec).pow_int(J_check)
            require(env_iv.le_frac(alpha_mat[k][-1]), f"Tail contraction j>J failed at k={k}")
        elif a_pts[k] > a_r:
            c_pos = IV.from_frac(beta[k] * (1 + (r - 1) * a_pts[k] / (a_pts[k] - a_r)), prec)
            env_iv = c_pos * IV.from_frac(a_pts[k] / a_max, prec).pow_int(J_check)
            require(env_iv.le_frac(alpha_mat[k][-1]), f"Tail contraction j>J failed at k={k}")
        else:
            c_ar = IV.from_frac(beta[k] * (r - 1) * a_pts[k] / (a_r - a_pts[k]), prec)
            env_iv = (
                c_ar * IV.from_frac(a_r / a_max, prec).pow_int(J_check)
                + beta_iv[k] * IV.from_frac(a_pts[k] / a_max, prec).pow_int(J_check)
            )
            require(env_iv.le_frac(alpha_mat[k][-1]), f"Tail contraction j>J failed at k={k}")

    # (b) Airtight self-consistent inductive closure for Y_k(L) <= K_env * w_k * rho_tail^{|L| - M} (|L| >= M)
    K_env = max(B_cert[M_cert][k] / w_vec[k] for k in range(K_pts))
    require(K_env * w_vec[idx_r] < Fraction(1, 1), "K_env * w_r >= 1")
    denom_lb = 1 + c_val * (1 - K_env * w_vec[idx_r])

    # Case A (m1 >= M, m2 = 0): (alpha @ w)[k] <= denom_lb * rho_tail * w[k]
    for k in range(K_pts):
        aw_k = sum((alpha_mat[k][i] * w_vec[i] for i in range(K_pts)), Fraction(0, 1))
        require(aw_k <= denom_lb * rho_tail * w_vec[k], f"Tail contraction Case A FAILED at k={k}")

    # Precompute rho_tail^m for m = 0..M_cert
    rho_pows = [Fraction(1, 1)]
    for _ in range(M_cert + 1):
        rho_pows.append(rho_pows[-1] * rho_tail)

    # Case B (m1 >= M, m2 >= 1): B_cert[m2][k] <= rho_tail^{m2} (1<=m2<=M) AND K_env*w[k] <= rho_tail^M
    for k in range(K_pts):
        require(K_env * w_vec[k] <= rho_pows[M_cert], f"Tail Case B (m2>M) FAILED at k={k}")
        for m2 in range(1, M_cert + 1):
            require(B_cert[m2][k] <= rho_pows[m2], f"Tail Case B (m2={m2}) FAILED at k={k}")

    # Case C (m1 < M, m2 >= M): mu[m1][k] <= rho_tail^{m1+1}
    for m1 in range(M_cert):
        for k in range(K_pts):
            require(mu_table[m1][k] <= rho_pows[m1 + 1], f"Tail Case C (m1={m1}) FAILED at k={k}")

    # Case D (m1 < M, m2 < M, m1 + m2 + 1 > M): mu[m1][k] * B_cert[m2][k] <= K_env * w[k] * rho_tail^{m1+m2+1-M}
    for m1 in range(M_cert):
        for m2 in range(M_cert - m1, M_cert):
            exp_tail = m1 + m2 + 1 - M_cert
            rhs_scale = K_env * rho_pows[exp_tail]
            mu_m1 = mu_table[m1]
            B_m2 = B_cert[m2]
            for k in range(K_pts):
                require(
                    mu_m1[k] * B_m2[k] <= rhs_scale * w_vec[k],
                    f"Tail Case D FAILED at m1={m1}, m2={m2}, k={k}",
                )

    # =========================================================================
    # 6. 12-exponential SIGNED log-series contradiction ([Gu2026] Prop 14.4)
    # =========================================================================
    SE = data["signed_exponential_bound"]
    gamma0 = parse_exact_frac(SE["gamma0"], "gamma0")
    p_list = [parse_exact_frac(x, f"p[{j}]") for j, x in enumerate(SE["p"])]
    c_list = [parse_exact_frac(x, f"c[{j}]") for j, x in enumerate(SE["c"])]
    require(len(p_list) == len(c_list) and len(p_list) >= 1, "Invalid signed_exponential_bound lengths")

    rho_dom = Fraction(4, 27)
    lam_list: list[Fraction] = []
    ell_iv_list: list[IV] = []
    bound_Hstar_max = Fraction(729, 589) ** 2

    for j_idx, pj in enumerate(p_list):
        require(Fraction(0, 1) < pj < Fraction(1, 2), f"p[{j_idx}] out of (0, 1/2)")
        hp = 1 - rho_dom * ((1 + pj) ** 2) / pj
        Ep = 1 - rho_dom * ((1 + pj) ** 2)
        require(hp > 0 and Ep > 0, f"h_rho(p[{j_idx}]) or E(p[{j_idx}]) <= 0")
        lam_j = hp / (rho_dom * ((1 + hp / Ep) ** 2))
        require(Fraction(0, 1) < lam_j < Fraction(1, 1), f"lambda[{j_idx}] out of (0, 1)")
        if j_idx > 0:
            require(lam_j > lam_list[-1], f"lambda list not strictly increasing at {j_idx}")
        lam_list.append(lam_j)

        # Verify ALL [Gu2026] Prop density hypotheses!
        Dlam = (1 - pj * pj) * (1 + hp / Ep) / Ep
        ustar = lam_j * rho_dom
        require(rho_dom * Dlam < Fraction(1, 1), f"rho*Dlam >= 1 at j={j_idx}")
        s0 = (rho_dom * Dlam) / (1 - rho_dom * Dlam)
        require(Fraction(0, 1) < s0 < Fraction(1, 3), f"s0* out of (0, 1/3) at j={j_idx}")
        h_s0 = 1 - rho_dom * ((1 + s0) ** 2) / s0
        b_s0 = rho_dom * (1 + s0) / s0
        Hstar = h_s0 / rho_dom
        require(Hstar < bound_Hstar_max, f"H* >= (729/589)^2 at j={j_idx}")

        # P(X) = X^2 - B_P X + Hstar, W* = larger root
        B_P = Hstar + Fraction(27, 16) * b_s0
        disc_P = B_P * B_P - 4 * Hstar
        require(disc_P > 0, f"disc_P <= 0 at j={j_idx}")
        Wstar_iv = (IV.from_frac(B_P, prec) + IV.from_frac(disc_P, prec).sqrt()).div_int(2)
        tV0_iv = (Wstar_iv - one_iv) / IV.from_frac(b_s0, prec)

        # Q(X) = X^2 - cstar X + (1/3) ustar, g* = smaller root
        cstar = Fraction(1, 3) + Fraction(4, 9) * ustar * Dlam
        disc_Q = cstar * cstar - Fraction(4, 3) * ustar
        require(disc_Q > 0, f"disc_Q <= 0 at j={j_idx}")
        sqrt_dQ = IV.from_frac(disc_Q, prec).sqrt()
        cstar_iv = IV.from_frac(cstar, prec)
        gstar_iv = (cstar_iv - sqrt_dQ).div_int(2)
        den_gdot = cstar_iv - gstar_iv.mul_int(2)  # = sqrt(disc_Q) > 0
        require(den_gdot.gt_zero(), f"c* - 2 g* <= 0 at j={j_idx}")
        den_tV = IV.from_frac(Fraction(1, 3), prec) - gstar_iv
        require(den_tV.gt_zero(), f"1/3 - g* <= 0 at j={j_idx}")

        gdot_iv = (
            IV.from_frac(Fraction(4, 9) * ustar, prec)
            - IV.from_frac(Fraction(4, 9) - Fraction(16, 27) * ustar * Dlam, prec) * gstar_iv
        ) / den_gdot
        tV_iv = (IV.from_frac(Fraction(1, 2), prec) - IV.from_frac(Fraction(4, 9), prec) * tV0_iv) / den_tV
        tVdot_iv = (
            one_iv
            + IV.from_frac(Fraction(16, 27), prec) * tV0_iv
            - (IV.from_frac(Fraction(4, 9), prec) - gdot_iv) * tV_iv
        ) / den_tV
        Vstar_iv = IV.from_frac(Fraction(1, 2), prec) + gstar_iv * tV_iv
        Vdot_iv = one_iv + gdot_iv * tV_iv + gstar_iv * tVdot_iv
        ell_iv = (
            IV.from_frac(Fraction(5, 9), prec) * Vstar_iv
            + IV.from_frac(Fraction(1, 6), prec) * Vdot_iv
        )
        ell_iv_list.append(ell_iv)

    # Pointwise check for m = 0..M_tail-1: log(1 + c*(1 - b_m)) > gamma0 - sum c_j * lam_j^m
    gamma0_iv = IV.from_frac(gamma0, prec)
    c_iv_list = [IV.from_frac(x, prec) for x in c_list]
    lam_iv_list = [IV.from_frac(x, prec) for x in lam_list]
    lam_pows_cur = [one_iv] * len(lam_list)
    rho_tail_iv = IV.from_frac(rho_tail, prec)
    b_tail_cur = IV.from_frac(K_env * w_vec[idx_r], prec)  # at m = M_cert

    min_pt_gap_iv = None
    for m in range(M_tail):
        if m <= M_cert:
            bm_iv = IV.from_frac(B_cert[m][idx_r], prec)
        else:
            b_tail_cur = b_tail_cur * rho_tail_iv
            bm_iv = b_tail_cur
        lhs_iv = iv_log(one_iv + c_iv * (one_iv - bm_iv))
        exp_sum_iv = zero_iv
        for j_idx in range(len(lam_list)):
            exp_sum_iv = exp_sum_iv + c_iv_list[j_idx] * lam_pows_cur[j_idx]
            lam_pows_cur[j_idx] = lam_pows_cur[j_idx] * lam_iv_list[j_idx]
        rhs_iv = gamma0_iv - exp_sum_iv
        gap_iv = lhs_iv - rhs_iv
        require(gap_iv.gt_zero(), f"Signed log-series pointwise bound FAILED at m={m}")
        if min_pt_gap_iv is None or gap_iv.lo < min_pt_gap_iv.lo:
            min_pt_gap_iv = gap_iv

    # Single-point infinite-tail domination for ALL m >= M_tail = 600:
    # 1. c_last > 0 and sum_{j < last, c_j < 0} |c_j| * (lam_j / lam_last)^{M_tail} < c_last
    #    => sum c_j * lam_j^m > 0 for ALL m >= M_tail
    require(c_list[-1] > 0, "c_last must be strictly positive for infinite tail domination")
    lam_last = lam_list[-1]
    neg_dom_iv = zero_iv
    for j_idx in range(len(lam_list) - 1):
        if c_list[j_idx] < 0:
            ratio_iv = IV.from_frac(lam_list[j_idx] / lam_last, prec).pow_int(M_tail)
            neg_dom_iv = neg_dom_iv + IV.from_frac(-c_list[j_idx], prec) * ratio_iv
    tail_exp_margin = IV.from_frac(c_list[-1], prec) - neg_dom_iv
    require(tail_exp_margin.gt_zero(), f"Infinite tail exponential domination FAILED at M_tail={M_tail}")

    # 2. log(1 + c*(1 - b_{M_tail})) > gamma0 => for ALL m >= M_tail (since b_m decreases):
    #    log(1 + c*(1 - b_m)) >= log(1 + c*(1 - b_{M_tail})) > gamma0 > gamma0 - sum c_j lam_j^m!
    b_Mtail_iv = b_tail_cur * rho_tail_iv  # b_tail_cur was at M_tail - 1
    tail_log_margin = iv_log(one_iv + c_iv * (one_iv - b_Mtail_iv)) - gamma0_iv
    require(tail_log_margin.gt_zero(), f"Infinite tail log(1+c(1-b_Mtail)) > gamma0 FAILED")

    # Final contradiction margin: alpha - sum c_j * ell_j > 0
    alpha_iv = iv_log(IV.from_frac(z * Bv / rho_dom, prec)) + gamma0_iv
    sum_c_ell_iv = zero_iv
    for j_idx in range(len(lam_list)):
        sum_c_ell_iv = sum_c_ell_iv + c_iv_list[j_idx] * ell_iv_list[j_idx]
    final_margin_iv = alpha_iv - sum_c_ell_iv
    require(final_margin_iv.gt_zero(), "Final contradiction margin alpha - sum c_j ell_j <= 0!")

    return {
        "wr": "C_30a_LB",
        "status": "PASS",
        "claimed_lb": str(claimed_lb),
        "forest_counts_by_size": forest_counts,
        "total_exact_forests": total_forests,
        "forest_exact_fraction_fallbacks": exact_fallback_checks,
        "moment_lp_duals_verified": (M_cert + 1) * K_pts,
        "dual_exact_fraction_fallbacks": dual_exact_fallbacks,
        "rho_tail": str(rho_tail),
        "M_tail_check": M_tail,
        "min_pointwise_log_gap_15d": list(min_pt_gap_iv.decimal_bounds(15)),
        "tail_exp_domination_margin_12d": list(tail_exp_margin.decimal_bounds(12)),
        "tail_log_margin_15d": list(tail_log_margin.decimal_bounds(15)),
        "final_contradiction_margin_15d": list(final_margin_iv.decimal_bounds(15)),
    }


if __name__ == "__main__":
    default_cert = (
        Path(__file__).resolve().parent.parent / "teorth_breaker_j" / "c30a_lb" / "c30a_lb_cert.json"
    )
    target = Path(sys.argv[1]) if len(sys.argv) > 1 else default_cert
    print(verify_c30a_lb(target))
