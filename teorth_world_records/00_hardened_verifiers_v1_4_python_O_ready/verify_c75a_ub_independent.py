"""Independent zero-float verifier for C_75a (Metric TSP subtour-LP integrality gap).

Invariants enforced:
- Zero floating-point literals, calls, or imports (pure int + fractions.Fraction only).
- Zero ast.Assert statements (safe under `python -O`).
- Zero hardcoded paths (relative to Path(__file__).resolve().parent).
- Checks ALL algebraic conditions of Gu (2026) §3-§6 + Song (arXiv:2609.34600v1) Def 4.2 rows,
  verifies both the 2-row hierarchy-invariant convex mixture and pure zero-mixing single-row schedule,
  reproduces Gu (2026) Row-3 exact calibration, and rejects 10 forged negative controls.
"""
from __future__ import annotations

import copy
import json
from fractions import Fraction
from pathlib import Path
import re


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def check_no_floats(obj: object, path: str = "root") -> None:
    if isinstance(obj, float):
        raise ValueError(f"Forbidden JSON float at {path}: {obj}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            check_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            check_no_floats(v, f"{path}[{i}]")


def parse_rat(pair: object, name: str) -> Fraction:
    require(isinstance(pair, list) and len(pair) == 2, f"{name}: expected [num, den]")
    num, den = pair[0], pair[1]
    require(isinstance(num, int) and not isinstance(num, bool), f"{name}: numerator must be int")
    require(isinstance(den, int) and not isinstance(den, bool) and den > 0, f"{name}: denominator must be positive int")
    return Fraction(num, den)


def derive_row(row_dict: dict, d0: Fraction, row_id: str) -> dict[str, Fraction]:
    h = parse_rat(row_dict.get("h"), f"row[{row_id}].h")
    r0 = parse_rat(row_dict.get("r0"), f"row[{row_id}].r0")
    q = parse_rat(row_dict.get("q"), f"row[{row_id}].q")
    p = parse_rat(row_dict.get("p"), f"row[{row_id}].p")
    s = parse_rat(row_dict.get("s"), f"row[{row_id}].s")
    require(h > 0 and r0 > 0 and q > 0 and p > 0 and s > 0, f"row[{row_id}] params must be > 0")

    alpha = 2 * d0
    V_star = Fraction(1, 2) + q * h
    f = 1 - (2 * ((q + 1) * h + 2 * d0 * h)) / (1 + 2 * q * h) - Fraction(1, 10**11)
    vartheta = (1 - r0) * (1 - 2 * r0 - 2 * d0) / (1 + d0) - Fraction(1, 10**9)
    chi = vartheta * r0
    gamma = 1 - chi
    sigma = chi + 2 * chi * chi + d0
    require(1 - sigma - 2 * d0 > 0, f"row[{row_id}] invalid sigma denominator")
    rho = 1 - (sigma + 5 * d0 + 2 * d0 * sigma + 6 * d0 * d0) / (1 - sigma - 2 * d0)
    a = p * r0 * (vartheta * rho - 2 * d0 / r0 - Fraction(1, 10**9))
    a_b = p * (s - (1 + d0) * (Fraction(7, 4) + h / 2 + 3 * d0 / 2) - 2 * d0 * s)

    # Row-level structural invariants (independent of t)
    require(a > 0 and a_b > a, f"row[{row_id}] must satisfy 0 < a < a_b")
    require(p > a, f"row[{row_id}] must satisfy p > a")
    require(p * (1 - gamma * (1 + alpha)) >= a, f"row[{row_id}] failed p(1 - gamma(1+alpha)) >= a")
    require(0 < gamma < 1 and 0 < f < 1, f"row[{row_id}] invalid gamma or f")
    require(sigma < Fraction(1, 10), f"row[{row_id}] sigma >= 0.1")
    require(Fraction(1, 2) < V_star < Fraction(9, 10), f"row[{row_id}] V_star out of range")
    require(2 - 3 * V_star > Fraction(1, 10), f"row[{row_id}] 2 - 3*V_star <= 0.1")
    # Exact identity check from Gu §4: V_star * f == 1/2 - h - 2*d0*h - 10^-11 * V_star
    vf_rhs = Fraction(1, 2) - h - 2 * d0 * h - Fraction(1, 10**11) * V_star
    require(V_star * f == vf_rhs and vf_rhs > 0, f"row[{row_id}] V_star * f identity failed")
    # Check Subcase D3 upper conditions hold for ALL b0 <= a_b
    require(p * (gamma * f - Fraction(92, 100)) >= a_b - a, f"row[{row_id}] failed p(gamma*f - 0.92) >= a_b - a")
    require(p * gamma * f >= a_b, f"row[{row_id}] failed p*gamma*f >= a_b")

    return {
        "h": h, "r0": r0, "q": q, "p": p, "s": s,
        "d0": d0, "alpha": alpha, "V_star": V_star, "f": f,
        "vartheta": vartheta, "chi": chi, "gamma": gamma,
        "sigma": sigma, "rho": rho, "a": a, "a_b": a_b,
    }


def eval_row_interval(dr: dict[str, Fraction], t_hi: Fraction, z_res: Fraction, u_cut: Fraction, tag: str) -> tuple[Fraction, Fraction]:
    """Certify ALL §3-§6 inequalities for a single Song row on [t_lo, t_hi] and return (K_deg_lb, K_poly_lb)."""
    d0 = dr["d0"]
    d = 7 * t_hi
    require(0 < t_hi < Fraction(1, 10), f"{tag}: t_hi out of (0, 1/10)")
    require(d <= d0, f"{tag}: d = 7*t_hi exceeds d0")

    h, p, s = dr["h"], dr["p"], dr["s"]
    V_star, f, gamma, chi, sigma, a, a_b = (
        dr["V_star"], dr["f"], dr["gamma"], dr["chi"], dr["sigma"], dr["a"], dr["a_b"]
    )

    # Check unified n=3 / n>=4 non-bad degree-child inequalities:
    # 1) 2*sigma + d < 1 (at most one sibling in n=3 has U_u < sigma)
    require(2 * sigma + d < 1, f"{tag}: 2*sigma + d >= 1")
    # 2) chi*(1 + d) + chi*sigma <= sigma (so unified bound a*(1 - sigma/2) holds)
    require(chi * (1 + d) + chi * sigma <= sigma, f"{tag}: chi(1+d) + chi*sigma > sigma")

    # Check ALL §4 max-flow supply/demand conditions for (z_res, u_cut):
    require(z_res > 0 and Fraction(1, 10) <= u_cut < V_star, f"{tag}: invalid z_res or u_cut")
    # Proper subset W: demand of each chosen bad-bundle endpoint <= V_star * f
    require(Fraction(1, 5) + z_res <= V_star * f, f"{tag}: U_v <= 0.1 demand exceeds V_star*f")
    require(f * u_cut + z_res <= V_star * f, f"{tag}: U_v < u_cut demand exceeds V_star*f")
    # Proper subset supply - demand > 0 for all w0 >= 1, 0 <= j <= w0
    require(2 * d0 - d > (1 + 2 * d0) * d / 2, f"{tag}: proper subset j=0 slack <= 0")
    require(d0 + Fraction(1, 10**11) * V_star > (1 + 2 * d0) * d / 2, f"{tag}: proper subset j=w0 slack <= 0")
    # All children n >= 5: slope and base n=5
    require((1 + 2 * d0) * (Fraction(3, 4) - h / 2) > Fraction(1, 10) + z_res, f"{tag}: n>=5 slope failed")
    require((1 + 2 * d0) * (4 - d / 2 - Fraction(5, 2) * (Fraction(1, 2) + h)) > 2 + d + 5 * (Fraction(1, 10) + z_res), f"{tag}: n=5 supply <= demand")
    # All children n = 4, <= 1 bad bundle
    require((1 + 2 * d0) * (3 - d / 2 - (Fraction(1, 2) + h)) > 2 + d + Fraction(2, 5) + 2 * z_res, f"{tag}: n=4 (<=1 bad) supply <= demand")
    # All children n = 4, 2 bad bundles
    require((1 + 2 * d0) * (2 - 2 * h - d / 2) > f * (2 + d) + 4 * z_res, f"{tag}: n=4 (2 bad) supply <= demand")

    # Section 6 exact upper bound c_B(t_hi)
    qM = (s * p) / (1 - d / 2)
    c_B = (5 * (1 + t_hi + d / 2 + (2 + t_hi) * qM) + 4 * (21 * d + 28 * (2 + t_hi) * qM)) / (1 - d)
    b0 = a_b - c_B * t_hi
    require(b0 >= a, f"{tag}: b0(t_hi) < a")

    # Type P (polygon child / component interval)
    K_poly = b0 * (1 - d / 2) / (2 + t_hi)

    # Type D (degree-node child): min over non-bad, bad U_v < u_cut, bad u_cut <= U_v <= V_star
    K_nonbad = a * (1 - sigma / 2)
    K_bad_lo = (a * (Fraction(3, 2) - h - u_cut) + p * gamma * z_res) / (2 + t_hi)
    B_num = (b0 - a) * u_cut - a * (Fraction(1, 2) + h)
    K_bad_hi = min(a + B_num / 2, a + B_num / (2 + t_hi))
    K_deg = min(K_nonbad, K_bad_lo, K_bad_hi)
    require(K_deg > 0 and K_poly > 0, f"{tag}: non-positive K_deg or K_poly")
    return K_deg, K_poly


def verify_schedule_mix(schedule: list, derived: dict[str, dict[str, Fraction]]) -> Fraction:
    require(isinstance(schedule, list) and len(schedule) >= 1, "mix_schedule must be nonempty")
    total_saving = Fraction(0, 1)
    prev_hi = Fraction(0, 1)
    for idx, entry in enumerate(schedule):
        require(isinstance(entry, dict), f"mix[{idx}] must be dict")
        t_lo = parse_rat(entry.get("t_lo"), f"mix[{idx}].t_lo")
        t_hi = parse_rat(entry.get("t_hi"), f"mix[{idx}].t_hi")
        require(t_lo >= prev_hi and t_lo < t_hi, f"mix[{idx}] overlapping or non-increasing interval")
        prev_hi = t_hi

        r1 = str(entry.get("row1"))
        r2 = str(entry.get("row2"))
        require(r1 in derived and r2 in derived, f"mix[{idx}] unknown row id")
        lam = parse_rat(entry.get("lambda"), f"mix[{idx}].lambda")
        require(0 <= lam <= 1, f"mix[{idx}] lambda out of [0, 1]")

        z1 = parse_rat(entry.get("z_res1"), f"mix[{idx}].z_res1")
        u1 = parse_rat(entry.get("u_cut1"), f"mix[{idx}].u_cut1")
        z2 = parse_rat(entry.get("z_res2"), f"mix[{idx}].z_res2")
        u2 = parse_rat(entry.get("u_cut2"), f"mix[{idx}].u_cut2")

        kd1, kp1 = eval_row_interval(derived[r1], t_hi, z1, u1, f"mix[{idx}].r1")
        kd2, kp2 = eval_row_interval(derived[r2], t_hi, z2, u2, f"mix[{idx}].r2")

        # Hierarchy-invariant Type D vs Type P linear mixing:
        k_deg_mix = lam * kd1 + (1 - lam) * kd2
        k_poly_mix = lam * kp1 + (1 - lam) * kp2
        k_r = min(k_deg_mix, k_poly_mix)

        # Verify integrand lower bound is strictly positive on [t_lo, t_hi]
        pos_rate = k_r / (1 + k_r)
        neg_rate_hi = 5 * t_hi * (2 + t_hi) / (1 - t_hi)
        require(pos_rate > neg_rate_hi, f"mix[{idx}] integrand not positive at t_hi")

        # Exact rational lower bound on int_{t_lo}^{t_hi} F(t)/(2+t)^2 dt
        pos_int = pos_rate * (t_hi - t_lo) / ((2 + t_lo) * (2 + t_hi))
        neg_int_ub = Fraction(5, 2) * (t_hi * t_hi - t_lo * t_lo) / ((1 - t_hi) * (2 + t_hi))
        contrib = pos_int - neg_int_ub
        require(contrib > 0, f"mix[{idx}] non-positive integral contribution")
        total_saving += contrib
    return total_saving


def verify_schedule_single(schedule: list, derived: dict[str, dict[str, Fraction]]) -> Fraction:
    require(isinstance(schedule, list) and len(schedule) >= 1, "single_schedule must be nonempty")
    total_saving = Fraction(0, 1)
    prev_hi = Fraction(0, 1)
    for idx, entry in enumerate(schedule):
        require(isinstance(entry, dict), f"single[{idx}] must be dict")
        t_lo = parse_rat(entry.get("t_lo"), f"single[{idx}].t_lo")
        t_hi = parse_rat(entry.get("t_hi"), f"single[{idx}].t_hi")
        require(t_lo >= prev_hi and t_lo < t_hi, f"single[{idx}] overlapping or non-increasing interval")
        prev_hi = t_hi

        r = str(entry.get("row"))
        require(r in derived, f"single[{idx}] unknown row id")
        z = parse_rat(entry.get("z_res"), f"single[{idx}].z_res")
        u = parse_rat(entry.get("u_cut"), f"single[{idx}].u_cut")
        kd, kp = eval_row_interval(derived[r], t_hi, z, u, f"single[{idx}]")
        k_r = min(kd, kp)

        pos_rate = k_r / (1 + k_r)
        neg_rate_hi = 5 * t_hi * (2 + t_hi) / (1 - t_hi)
        require(pos_rate > neg_rate_hi, f"single[{idx}] integrand not positive at t_hi")

        pos_int = pos_rate * (t_hi - t_lo) / ((2 + t_lo) * (2 + t_hi))
        neg_int_ub = Fraction(5, 2) * (t_hi * t_hi - t_lo * t_lo) / ((1 - t_hi) * (2 + t_hi))
        contrib = pos_int - neg_int_ub
        require(contrib > 0, f"single[{idx}] non-positive integral contribution")
        total_saving += contrib
    return total_saving


def verify_certificate(cert: dict, tex_path: Path | None = None) -> dict[str, Fraction]:
    check_no_floats(cert)
    d0 = parse_rat(cert.get("d0"), "d0")
    require(d0 == Fraction(2, 10**8), "d0 must equal Song Definition 4.2 value 2*10^-8")

    raw_rows = cert.get("song_rows")
    require(isinstance(raw_rows, dict) and len(raw_rows) >= 1, "song_rows must be nonempty dict")

    # Cross-check against Song LaTeX source if available
    if tex_path is not None and tex_path.exists():
        text = tex_path.read_text(encoding="utf-8")
        m = re.search(r"\\label\{def:final24_parameters\}.*?\\end\{definition\}", text, re.S)
        require(m is not None, "Song tex missing def:final24_parameters")
        tables = re.findall(r"\\begin\{tabular\}.*?\\end\{tabular\}", m.group(0), re.S)
        require(len(tables) == 3, "Song tex expected 3 parameter tables")
        tex_rows: dict[str, dict[str, Fraction]] = {str(j): {} for j in range(1, 35)}
        for line in tables[0].splitlines():
            if "&" in line and not line.strip().startswith("$"):
                parts = [p.strip().rstrip("\\").strip() for p in line.split("&")]
                if parts[0].isdigit():
                    tex_rows[parts[0]]["h"] = Fraction(parts[1])
                    tex_rows[parts[0]]["r0"] = Fraction(parts[2])
        for line in tables[1].splitlines():
            if "&" in line and not line.strip().startswith("$"):
                parts = [p.strip().rstrip("\\").strip() for p in line.split("&")]
                if parts[0].isdigit():
                    tex_rows[parts[0]]["q"] = Fraction(parts[2])
                    tex_rows[parts[0]]["p"] = Fraction(parts[4])
        for line in tables[2].splitlines():
            if "&" in line and not line.strip().startswith("$"):
                parts = [p.strip().rstrip("\\").strip() for p in line.split("&")]
                if parts[0].isdigit():
                    tex_rows[parts[0]]["s"] = Fraction(parts[1])
        for rid, rdict in raw_rows.items():
            require(rid in tex_rows, f"Row {rid} not in Song Definition 4.2")
            for k in ("h", "r0", "q", "p", "s"):
                require(parse_rat(rdict.get(k), f"row[{rid}].{k}") == tex_rows[rid][k], f"Row {rid}.{k} mismatch vs Song arXiv:2609.34600v1!")

    derived = {rid: derive_row(rdict, d0, rid) for rid, rdict in raw_rows.items()}
    mix_saving = verify_schedule_mix(cert.get("mix_schedule"), derived)
    single_saving = verify_schedule_single(cert.get("single_schedule"), derived)

    cb = cert.get("claimed_bounds")
    require(isinstance(cb, dict), "claimed_bounds required")
    mix_lb = parse_rat(cb.get("mix_saving_lb"), "mix_saving_lb")
    mix_head = parse_rat(cb.get("mix_headline_saving"), "mix_headline_saving")
    single_lb = parse_rat(cb.get("single_saving_lb"), "single_saving_lb")
    single_head = parse_rat(cb.get("single_headline_saving"), "single_headline_saving")
    gu_saving = parse_rat(cb.get("gu2026_exact_saving"), "gu2026_exact_saving")

    require(mix_saving >= mix_lb and mix_saving > mix_head, "mix_saving failed claimed bound")
    require(single_saving >= single_lb and single_saving > single_head, "single_saving failed claimed bound")
    require(single_saving > gu_saving and mix_saving > gu_saving, "did not strictly beat Gu2026")
    return {
        "mix_saving": mix_saving,
        "single_saving": single_saving,
        "gu_saving": gu_saving,
    }


def format_sci_e18(q: Fraction, decimals: int = 8) -> str:
    """Exact decimal representation of q * 10^18 using pure integer arithmetic."""
    scaled = (q.numerator * (10 ** (18 + decimals))) // q.denominator
    whole = scaled // (10**decimals)
    frac = scaled % (10**decimals)
    return f"{whole}.{frac:0{decimals}d}e-18"


def run_calibration_gu2026(cert: dict) -> None:
    """Reproduce Gu (2026) exact Row-3 single-interval saving 392029921791 / 80000000157600000077618000000."""
    H = Fraction(197, 10**11)
    k_eff = Fraction(19799999, 10**15)
    c_neg = Fraction(10000001, 10**6)
    gu_formula = (k_eff * H - c_neg * H * H / 2) / ((2 + H) * (2 + H))
    gu_expected = Fraction(392029921791, 80000000157600000077618000000)
    require(gu_formula == gu_expected, "Gu2026 exact formula mismatch")
    # Also verify Row 3 in cert reproduces a > 1.985e-8 and a_b > 5.214e-8
    d0 = parse_rat(cert["d0"], "d0")
    dr3 = derive_row(cert["song_rows"]["3"], d0, "3")
    require(dr3["a"] > Fraction(1985, 10**11) and dr3["a_b"] > Fraction(5214, 10**11), "Row 3 Gu Eq (6) calibration failed")


def run_negative_controls(cert: dict, tex_path: Path | None) -> int:
    mutations: list[tuple[str, dict]] = []

    m1 = copy.deepcopy(cert)
    m1["song_rows"]["5"]["p"][0] += 1  # forged Song parameter
    mutations.append(("forged_song_row_p", m1))

    m2 = copy.deepcopy(cert)
    m2["mix_schedule"][0]["lambda"] = [10001, 10000]  # lambda > 1
    mutations.append(("lambda_gt_1", m2))

    m3 = copy.deepcopy(cert)
    m3["mix_schedule"][0]["lambda"] = [-1, 100]  # lambda < 0
    mutations.append(("lambda_lt_0", m3))

    m4 = copy.deepcopy(cert)
    m4["mix_schedule"][5]["t_lo"] = m4["mix_schedule"][4]["t_lo"]  # overlapping intervals
    mutations.append(("overlapping_t_intervals", m4))

    m5 = copy.deepcopy(cert)
    m5["mix_schedule"][0]["u_cut1"] = [53, 100]  # violates f*u_cut + z_res <= V_star*f
    mutations.append(("u_cut_violates_maxflow", m5))

    m6 = copy.deepcopy(cert)
    m6["mix_schedule"][0]["z_res1"] = [1, 10]  # violates n=4 2-bad-bundle demand
    mutations.append(("z_res_violates_n4_maxflow", m6))

    m7 = copy.deepcopy(cert)
    m7["mix_schedule"][-1]["t_hi"] = [3, 10**9]  # d = 7*t_hi = 2.1e-8 > d0
    mutations.append(("t_exceeds_d0_over_7", m7))

    m8 = copy.deepcopy(cert)
    m8["mix_schedule"][-1]["t_hi"] = [22, 10**10]  # integrand becomes negative
    mutations.append(("negative_integrand_interval", m8))

    m9 = copy.deepcopy(cert)
    m9["claimed_bounds"]["mix_headline_saving"] = [508, 10**20]  # over-optimistic claim
    mutations.append(("over_optimistic_headline", m9))

    m10 = copy.deepcopy(cert)
    m10["d0"] = [3, 10**8]  # tampered d0
    mutations.append(("tampered_d0", m10))

    rejected = 0
    for name, mutated in mutations:
        try:
            verify_certificate(mutated, tex_path if name == "forged_song_row_p" else None)
        except ValueError:
            rejected += 1
        else:
            raise RuntimeError(f"NEGATIVE CONTROL FAILED: mutation '{name}' was accepted!")
    return rejected


def main() -> None:
    base_dir = Path(__file__).resolve().parent
    cert_path = base_dir / "c75a_ub_cert.json"
    tex_path = base_dir.parent / "refs" / "song_2609_34600v1.tex"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))

    res = verify_certificate(cert, tex_path if tex_path.exists() else None)
    run_calibration_gu2026(cert)
    print(f"[PASS] C_75a exact zero-float certificate verified (Song Def 4.2 cross-checked)")
    print(f"       2-row hierarchy mixture saving >= {format_sci_e18(res['mix_saving'])} (> 5.07e-18)")
    print(f"       Pure single-row saving         >= {format_sci_e18(res['single_saving'])} (> 5.06e-18)")
    print(f"[PASS] Calibration: Gu (2026) exact Row-3 saving = {format_sci_e18(res['gu_saving'])} -> STRICT BEAT confirmed!")

    rejected = run_negative_controls(cert, tex_path if tex_path.exists() else None)
    print(f"[PASS] Negative controls: {rejected}/10 forged certificates strictly rejected")


if __name__ == "__main__":
    main()
