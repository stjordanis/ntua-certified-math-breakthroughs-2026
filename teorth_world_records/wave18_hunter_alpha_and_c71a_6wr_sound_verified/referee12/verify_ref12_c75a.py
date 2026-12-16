#!/usr/bin/env python3
"""Referee #12 COMPLETELY INDEPENDENT verifier for WR-46 (C_75a UB, Metric TSP Subtour-LP gap).

Hostile verification features beyond Hunter Alpha's verifier:
- Cross-checks ALL 34 rows of Song arXiv:2609.34600v1 Def 4.2 directly from song_2609_34600v1.tex,
  PLUS verifies Song's own row-level conditions (0.92 <= gamma*f, p*gamma*f >= a, etc.).
- Checks the TRUE EXACT n=3 Subcase 3.1 (U_v < sigma) AND Subcase 3.2 (sibling U_u < sigma)
  inequalities keeping c_horiz = p*(1 - gamma*(1+alpha)) (NOT just Hunter Alpha's proxy
  chi*(1+d)+chi*sigma <= sigma, which is insufficient on its own if c_horiz == a!).
- Checks ALL max-flow min-cut cases (proper subset j=0 & j=w0, n>=5 slope & base, n=4 <=1 bad,
  n=4 2 bad), exact c_B(t_hi), exact positive integral and conservative negative integral,
  for BOTH the 2-row hierarchy-invariant mixture AND the zero-mixing pure single-row corollary.
- Zero floats, zero assert statements.
"""
from __future__ import annotations

import json
import sys
import re
from fractions import Fraction
from pathlib import Path


def fail(msg: str) -> None:
    raise ValueError(f"[REF12-C75A REJECT] {msg}")


def reject_float(s: str):
    fail(f"JSON float forbidden: {s}")


def parse_rat(pair: object, name: str) -> Fraction:
    if not (isinstance(pair, list) and len(pair) == 2):
        fail(f"{name}: bad rat pair")
    n, d = pair
    if isinstance(n, bool) or isinstance(d, bool) or not (isinstance(n, int) and isinstance(d, int)) or d <= 0:
        fail(f"{name}: bad int entries")
    return Fraction(n, d)


def parse_song_tex(tex_path: Path) -> dict[str, dict[str, Fraction]]:
    text = tex_path.read_text(encoding="utf-8")
    m = re.search(r"\\label\{def:final24_parameters\}.*?\\end\{definition\}", text, re.S)
    if not m:
        fail("def:final24_parameters not found in Song tex")
    tables = re.findall(r"\\begin\{tabular\}.*?\\end\{tabular\}", m.group(0), re.S)
    if len(tables) != 3:
        fail(f"expected 3 tables in Song Def 4.2, found {len(tables)}")
    rows: dict[str, dict[str, Fraction]] = {str(j): {} for j in range(1, 35)}
    for line in tables[0].splitlines():
        if "&" in line and not line.strip().startswith("$"):
            parts = [p.strip().rstrip("\\").strip() for p in line.split("&")]
            if parts[0].isdigit():
                rows[parts[0]]["h"] = Fraction(parts[1])
                rows[parts[0]]["r0"] = Fraction(parts[2])
    for line in tables[1].splitlines():
        if "&" in line and not line.strip().startswith("$"):
            parts = [p.strip().rstrip("\\").strip() for p in line.split("&")]
            if parts[0].isdigit():
                rows[parts[0]]["q"] = Fraction(parts[2])
                rows[parts[0]]["p"] = Fraction(parts[4])
    for line in tables[2].splitlines():
        if "&" in line and not line.strip().startswith("$"):
            parts = [p.strip().rstrip("\\").strip() for p in line.split("&")]
            if parts[0].isdigit():
                rows[parts[0]]["s"] = Fraction(parts[1])
    for j in range(1, 35):
        if set(rows[str(j)].keys()) != {"h", "r0", "q", "p", "s"}:
            fail(f"incomplete Song row {j}")
    return rows


def derive_song_row(rd: dict[str, Fraction], d0: Fraction, rid: str) -> dict[str, Fraction]:
    h, r0, q, p, s = rd["h"], rd["r0"], rd["q"], rd["p"], rd["s"]
    if not (h > 0 and r0 > 0 and q > 0 and p > 0 and s > 0):
        fail(f"row {rid} nonpositive param")
    alpha = 2 * d0
    V_star = Fraction(1, 2) + q * h
    f = 1 - (2 * ((q + 1) * h + 2 * d0 * h)) / (1 + 2 * q * h) - Fraction(1, 10**11)
    vartheta = (1 - r0) * (1 - 2 * r0 - 2 * d0) / (1 + d0) - Fraction(1, 10**9)
    chi = vartheta * r0
    gamma = 1 - chi
    sigma = chi + 2 * chi * chi + d0
    if not (1 - sigma - 2 * d0 > 0):
        fail(f"row {rid} sigma denom <= 0")
    rho = 1 - (sigma + 5 * d0 + 2 * d0 * sigma + 6 * d0 * d0) / (1 - sigma - 2 * d0)
    a = p * r0 * (vartheta * rho - 2 * d0 / r0 - Fraction(1, 10**9))
    a_b = p * (s - (1 + d0) * (Fraction(7, 4) + h / 2 + 3 * d0 / 2) - 2 * d0 * s)
    c_horiz = p * (1 - gamma * (1 + alpha))

    if not (0 < a < a_b and p > a and c_horiz >= a):
        fail(f"row {rid} ordering failed")
    if not (Fraction(1, 2) < gamma < 1 and 0 < f < 1 and sigma < Fraction(1, 10)):
        fail(f"row {rid} gamma/f/sigma range failed")
    if not (Fraction(1, 2) < V_star < Fraction(9, 10) and 2 - 3 * V_star > Fraction(1, 10)):
        fail(f"row {rid} V_star range failed")
    if not (V_star * f == Fraction(1, 2) - h - 2 * d0 * h - Fraction(1, 10**11) * V_star):
        fail(f"row {rid} V_star*f identity failed")
    if not (gamma * f >= Fraction(92, 100)):
        fail(f"row {rid} Song 0.92 <= gamma*f failed")
    if not (p * (gamma * f - Fraction(92, 100)) >= a_b - a and p * gamma * f >= a_b):
        fail(f"row {rid} Subcase D3 conditions failed")

    return {
        "h": h, "r0": r0, "q": q, "p": p, "s": s, "d0": d0, "alpha": alpha,
        "V_star": V_star, "f": f, "vartheta": vartheta, "chi": chi, "gamma": gamma,
        "sigma": sigma, "rho": rho, "a": a, "a_b": a_b, "c_horiz": c_horiz,
    }


def eval_row_hostile(dr: dict[str, Fraction], t_hi: Fraction, z_res: Fraction, u_cut: Fraction, tag: str) -> tuple[Fraction, Fraction]:
    d0 = dr["d0"]
    d = 7 * t_hi
    if not (0 < t_hi < Fraction(1, 10) and d <= d0):
        fail(f"{tag}: t_hi or d out of range")
    h, p, s = dr["h"], dr["p"], dr["s"]
    V_star, f, gamma, chi, sigma, a, a_b, c_horiz = (
        dr["V_star"], dr["f"], dr["gamma"], dr["chi"], dr["sigma"], dr["a"], dr["a_b"], dr["c_horiz"]
    )

    # 1. Exact non-bad degree-node child bound K_nonbad = a*(1 - sigma/2) for ALL n >= 3:
    # (a) n >= 4 (all siblings have l_u <= gamma*f_u):
    #     if U_v <= 0.1: Z_v=2, 2*gamma >= 1 => g/x >= a
    #     if U_v > 0.1: g/x >= a*(1 - chi*(1+d)/2) >= a*(1 - sigma/2) iff chi*(1+d) <= sigma
    if not (chi * (1 + d) <= sigma):
        fail(f"{tag}: n>=4 non-bad condition chi*(1+d) <= sigma failed")
    # (b) n = 3: at most ONE child has U < sigma iff 2*sigma + d < 1
    if not (2 * sigma + d < 1):
        fail(f"{tag}: n=3 uniqueness 2*sigma + d < 1 failed")
    # (c) n = 3 Subcase 3.1 (U_v < sigma, both siblings >= sigma):
    #     g(delta v)/x_v >= c_horiz - (c_horiz + p*chi - a)*sigma / 2 (since c_horiz + p*chi - a > 0, min at x_v = 2)
    K_nonbad = a * (1 - sigma / 2)
    if not (c_horiz + p * chi - a > 0):
        fail(f"{tag}: unexpected sign in n=3 Subcase 3.1")
    r_31 = c_horiz - (c_horiz + p * chi - a) * sigma / 2
    if not (r_31 >= K_nonbad):
        fail(f"{tag}: EXACT n=3 Subcase 3.1 FAILED against K_nonbad!")
    # (d) n = 3 Subcase 3.2 (one sibling u1 has U_u1 < sigma; v and u2 have U >= sigma):
    #     g(delta v) >= c_horiz*(x_v - U_v) + a*(1-chi)*U_v - p*chi*sigma
    #     Since c_horiz > a*(1-chi), minimized at U_v = 1+d and x_v = 2 (provided numerator of -1/x_v term > 0)
    if not (c_horiz > a * (1 - chi)):
        fail(f"{tag}: unexpected sign in n=3 Subcase 3.2")
    num_32 = (c_horiz - a * (1 - chi)) * (1 + d) + p * chi * sigma
    if not (num_32 > 0):
        fail(f"{tag}: unexpected num_32 sign")
    r_32 = c_horiz - num_32 / 2
    if not (r_32 >= K_nonbad):
        fail(f"{tag}: EXACT n=3 Subcase 3.2 FAILED against K_nonbad!")

    # 2. All max-flow conditions for (z_res, u_cut):
    if not (z_res > 0 and Fraction(1, 10) <= u_cut < V_star):
        fail(f"{tag}: bad z_res or u_cut")
    if not (Fraction(1, 5) + z_res <= V_star * f and f * u_cut + z_res <= V_star * f):
        fail(f"{tag}: proper subset demand exceeded V_star*f")
    if not (2 * d0 - d > (1 + 2 * d0) * d / 2 and d0 + Fraction(1, 10**11) * V_star > (1 + 2 * d0) * d / 2):
        fail(f"{tag}: proper subset slack <= 0")
    if not ((1 + 2 * d0) * (Fraction(3, 4) - h / 2) > Fraction(1, 10) + z_res):
        fail(f"{tag}: n>=5 slope failed")
    if not ((1 + 2 * d0) * (4 - d / 2 - Fraction(5, 2) * (Fraction(1, 2) + h)) > 2 + d + 5 * (Fraction(1, 10) + z_res)):
        fail(f"{tag}: n=5 supply failed")
    if not ((1 + 2 * d0) * (3 - d / 2 - (Fraction(1, 2) + h)) > 2 + d + Fraction(2, 5) + 2 * z_res):
        fail(f"{tag}: n=4 <=1 bad failed")
    if not ((1 + 2 * d0) * (2 - 2 * h - d / 2) > f * (2 + d) + 4 * z_res):
        fail(f"{tag}: n=4 2 bad failed")

    # 3. Exact Section 6 c_B(t_hi) and Type P / Type D bounds
    qM = (s * p) / (1 - d / 2)
    c_B = (5 * (1 + t_hi + d / 2 + (2 + t_hi) * qM) + 4 * (21 * d + 28 * (2 + t_hi) * qM)) / (1 - d)
    b0 = a_b - c_B * t_hi
    if not (b0 >= a):
        fail(f"{tag}: b0 < a")
    K_poly = b0 * (1 - d / 2) / (2 + t_hi)
    K_bad_lo = (a * (Fraction(3, 2) - h - u_cut) + p * gamma * z_res) / (2 + t_hi)
    if not (K_bad_lo > 0):
        fail(f"{tag}: K_bad_lo <= 0")
    B_num = (b0 - a) * u_cut - a * (Fraction(1, 2) + h)
    K_bad_hi = min(a + B_num / 2, a + B_num / (2 + t_hi))
    K_deg = min(K_nonbad, K_bad_lo, K_bad_hi)
    if not (K_deg > 0 and K_poly > 0):
        fail(f"{tag}: nonpositive K")
    return K_deg, K_poly


def integrate_interval(t_lo: Fraction, t_hi: Fraction, k_r: Fraction, tag: str) -> Fraction:
    pos_rate = k_r / (1 + k_r)
    neg_rate_hi = 5 * t_hi * (2 + t_hi) / (1 - t_hi)
    if not (pos_rate > neg_rate_hi):
        fail(f"{tag}: integrand not positive at t_hi")
    pos_int = pos_rate * (t_hi - t_lo) / ((2 + t_lo) * (2 + t_hi))
    neg_int_ub = Fraction(5, 2) * (t_hi * t_hi - t_lo * t_lo) / ((1 - t_hi) * (2 + t_hi))
    contrib = pos_int - neg_int_ub
    if not (contrib > 0):
        fail(f"{tag}: nonpositive contrib")
    return contrib


def fmt_e18(q: Fraction, decimals: int = 10) -> str:
    sc = (q.numerator * (10 ** (18 + decimals))) // q.denominator
    return f"{sc // 10**decimals}.{sc % 10**decimals:0{decimals}d}e-18"


def verify_c75a_independent(cert: dict, tex_path: Path | None = None) -> dict:
    d0 = parse_rat(cert.get("d0"), "d0")
    if d0 != Fraction(2, 10**8):
        fail("d0 != 2e-8")
    tex_rows = parse_song_tex(tex_path) if (tex_path is not None and tex_path.exists()) else None
    raw_rows = cert.get("song_rows")
    if not isinstance(raw_rows, dict) or not raw_rows:
        fail("missing song_rows")

    derived = {}
    for rid, rd in raw_rows.items():
        parsed = {k: parse_rat(rd.get(k), f"row[{rid}].{k}") for k in ("h", "r0", "q", "p", "s")}
        if tex_rows is not None:
            if rid not in tex_rows:
                fail(f"row {rid} not in Song Def 4.2")
            for k in ("h", "r0", "q", "p", "s"):
                if parsed[k] != tex_rows[rid][k]:
                    fail(f"row {rid}.{k} mismatch vs Song tex")
        derived[rid] = derive_song_row(parsed, d0, rid)

    # Mix schedule
    mix_sched = cert.get("mix_schedule")
    if not isinstance(mix_sched, list) or not mix_sched:
        fail("bad mix_schedule")
    tot_mix = Fraction(0, 1)
    prev = Fraction(0, 1)
    for i, e in enumerate(mix_sched):
        t_lo = parse_rat(e.get("t_lo"), f"mix[{i}].t_lo")
        t_hi = parse_rat(e.get("t_hi"), f"mix[{i}].t_hi")
        if not (t_lo >= prev and t_lo < t_hi):
            fail(f"mix[{i}] interval order")
        prev = t_hi
        r1, r2 = str(e.get("row1")), str(e.get("row2"))
        if r1 not in derived or r2 not in derived:
            fail(f"mix[{i}] unknown row")
        lam = parse_rat(e.get("lambda"), f"mix[{i}].lambda")
        if not (0 <= lam <= 1):
            fail(f"mix[{i}] lambda out of [0,1]")
        kd1, kp1 = eval_row_hostile(derived[r1], t_hi, parse_rat(e.get("z_res1"), "z1"), parse_rat(e.get("u_cut1"), "u1"), f"mix[{i}].r1")
        kd2, kp2 = eval_row_hostile(derived[r2], t_hi, parse_rat(e.get("z_res2"), "z2"), parse_rat(e.get("u_cut2"), "u2"), f"mix[{i}].r2")
        k_r = min(lam * kd1 + (1 - lam) * kd2, lam * kp1 + (1 - lam) * kp2)
        tot_mix += integrate_interval(t_lo, t_hi, k_r, f"mix[{i}]")

    # Single schedule
    sing_sched = cert.get("single_schedule")
    if not isinstance(sing_sched, list) or not sing_sched:
        fail("bad single_schedule")
    tot_single = Fraction(0, 1)
    prev = Fraction(0, 1)
    for i, e in enumerate(sing_sched):
        t_lo = parse_rat(e.get("t_lo"), f"single[{i}].t_lo")
        t_hi = parse_rat(e.get("t_hi"), f"single[{i}].t_hi")
        if not (t_lo >= prev and t_lo < t_hi):
            fail(f"single[{i}] interval order")
        prev = t_hi
        r = str(e.get("row"))
        if r not in derived:
            fail(f"single[{i}] unknown row")
        kd, kp = eval_row_hostile(derived[r], t_hi, parse_rat(e.get("z_res"), "z"), parse_rat(e.get("u_cut"), "u"), f"single[{i}]")
        tot_single += integrate_interval(t_lo, t_hi, min(kd, kp), f"single[{i}]")

    cb = cert.get("claimed_bounds")
    if not isinstance(cb, dict):
        fail("missing claimed_bounds")
    mix_lb = parse_rat(cb.get("mix_saving_lb"), "mix_saving_lb")
    mix_head = parse_rat(cb.get("mix_headline_saving"), "mix_headline_saving")
    sing_lb = parse_rat(cb.get("single_saving_lb"), "single_saving_lb")
    sing_head = parse_rat(cb.get("single_headline_saving"), "single_headline_saving")
    gu_saving = parse_rat(cb.get("gu2026_exact_saving"), "gu2026_exact_saving")
    if gu_saving != Fraction(392029921791, 80000000157600000077618000000):
        fail("gu2026_exact_saving mismatch vs live teorth/optimizationproblems")
    if not (tot_mix >= mix_lb and tot_mix > mix_head and tot_mix > Fraction(5073, 10**21)):
        fail("mix saving failed")
    if not (tot_single >= sing_lb and tot_single > sing_head and tot_single > Fraction(5063, 10**21)):
        fail("single saving failed")
    if not (tot_single > gu_saving and tot_mix > gu_saving):
        fail("did not beat Gu2026")

    return {
        "status": "PASS",
        "mix_intervals": len(mix_sched),
        "single_intervals": len(sing_sched),
        "mix_saving": fmt_e18(tot_mix),
        "single_saving": fmt_e18(tot_single),
        "gu2026_saving": fmt_e18(gu_saving),
        "exact_n3_subcases_31_32_certified": True,
        "song_tex_crosschecked": tex_rows is not None,
    }


def main() -> None:
    cert_path = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else (Path(__file__).resolve().parent.parent / "c75a_ub" / "c75a_ub_cert.json")
    default_tex = Path(__file__).resolve().parent.parent / "refs" / "song_2609_34600v1.tex"
    tex_path = Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else (default_tex if default_tex.exists() else None)
    cert = json.loads(cert_path.read_text(encoding="utf-8"), parse_float=reject_float)
    res = verify_c75a_independent(cert, tex_path)
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
