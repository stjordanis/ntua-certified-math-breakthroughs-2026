#!/usr/bin/env python3
"""
Hostile Referee #14 Clean-Room Engine-3 Verifier for C_17a UB (WR #52):
  Diagonal Ramsey Constant limsup R(k, k)^{1/k} < 3421997331 / 10^9 = 3.421997331 < 3.422.

ZERO shared code with Hunter Delta's Engine 1 or Engine 2:
  - Independently re-derives [Gu2026] Lemmas 3.6-3.10 and Propositions 3.2/3.5 directly from
    exact fractions.Fraction arithmetic.
  - Uses mpmath.iv outward interval arithmetic at 120 decimal digits (~400 bits) as a
    third independent transcendental engine (distinct from Hunter Delta's custom fixed-point
    and Julia MPFR) to bracket L(t) >= ln(t) and exp(c_star) < 3421997331/10^9.
  - Audits maximum bit-length of ALL cached rational L(t) arguments (to verify Julia's
    512-bit BigFloat rational conversion accuracy on this certificate).
  - Zero floats, zero ast.Assert, zero eval/exec/pickle/shell=True, zero hardcoded paths.
"""
from __future__ import annotations

import hashlib
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

from mpmath import iv


class Ref14Error(ValueError):
    """Explicit clean-room verification failure (active under python -O)."""


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise Ref14Error(msg)


def reject_float(tok: str):
    raise Ref14Error(f"Forbidden JSON float token: {tok}")


def parse_q(val, name: str) -> Fraction:
    must(isinstance(val, str) and len(val) > 0, f"{name}: expected non-empty rational string")
    for ch in (".", "e", "E", " ", "\t", "\n", "\r", "+", "_"):
        must(ch not in val, f"{name}: forbidden char in {val!r}")
    if "/" in val:
        parts = val.split("/")
        must(len(parts) == 2 and parts[0] != "" and parts[1] != "", f"{name}: bad fraction {val!r}")
        p = int(parts[0])
        q = int(parts[1])
        must(q > 0, f"{name}: nonpositive den")
        return Fraction(p, q)
    return Fraction(int(val), 1)


def parse_i(val, name: str) -> int:
    must(type(val) is int, f"{name}: expected int, got {type(val).__name__}")
    return val


def exact_keys(d: dict, expected: set[str], name: str) -> None:
    must(isinstance(d, dict), f"{name}: expected dict")
    got = set(d.keys())
    must(got == expected, f"{name}: keys mismatch missing={sorted(expected - got)} extra={sorted(got - expected)}")


def rd_down(x: Fraction, sc: int) -> Fraction:
    return Fraction((x.numerator * sc) // x.denominator, sc)


def rd_up(x: Fraction, sc: int) -> Fraction:
    return Fraction(-((-x.numerator * sc) // x.denominator), sc)


def frac_to_iv(q: Fraction):
    """Exact outward mpmath.iv enclosure of a rational p/q via integer division inside iv."""
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)


def build_upper_log(scale: int):
    """Clean-room implementation of [Gu2026] Lemma 3.6 rational upper logarithm L(t) >= ln(t)."""
    memo: dict[Fraction, Fraction] = {}
    S = scale
    S2 = S * S

    def base_log(t: Fraction) -> Fraction:
        must(Fraction(1, 4) <= t <= Fraction(4, 1), f"base_log out of [1/4,4]: {t}")
        p, q = t.numerator, t.denominator
        u = -((-((p - q) * S)) // (p + q))
        u2 = u * u
        v = u
        acc = 1
        for k in range(1, 80, 2):
            acc += -((-(2 * v)) // k)
            if k < 79:
                v = -((-(u2 * v)) // S2)
        return Fraction(acc, S)

    L_half = base_log(Fraction(1, 2))
    L_two = base_log(Fraction(2, 1))
    memo[Fraction(1, 2)] = L_half
    memo[Fraction(2, 1)] = L_two

    def L(t: Fraction) -> Fraction:
        hit = memo.get(t)
        if hit is not None:
            return hit
        must(t > 0, f"L(t) requires t > 0, got {t}")
        orig = t
        shift = Fraction(0)
        while t < Fraction(1, 4):
            t *= 2
            shift += L_half
        while t > Fraction(4, 1):
            t /= 2
            shift += L_two
        val = base_log(t) + shift
        memo[orig] = val
        return val

    return L, memo


def kl_div_upper(L, p: Fraction, r: Fraction) -> Fraction:
    must(0 < p < 1 and 0 <= r < 1, "kl_div domain")
    a = p + (1 - p) * r
    return a * L(a / p) + (1 - p) * (1 - r) * L(1 - r)


def initial_pair_bound(L, sc: int, a: Fraction, b: Fraction, p: Fraction, s: Fraction):
    """[Gu2026] Lemma 3.7 (Initial coefficients) + Newton seed for r."""
    must(0 < p < 1 and 0 < s < 1 and a > 0 and b > 0, "initial domain")
    L_ip = L(Fraction(1, 1) / p)
    Lam = L(Fraction(1, 1) / (1 - s))
    Ts = (1 - s) * (a - L_ip) / (1 - p)
    u = Fraction(1, 1)
    for _ in range(5):
        Z = L(1 + u / p)
        V = s + Lam * u
        denom = Lam * Z + V / (p + u)
        must(denom > 0, "initial Newton denom <= 0")
        u = rd_down(u - (Z * V - Ts) / denom, sc)
    must(u > 0, "initial u <= 0")
    r = rd_down(u / (1 + u), sc)
    must(0 < r < 1, "initial r out of (0,1)")
    w = rd_down((a - L_ip) / (Lam + s * (1 - r) / r), sc)
    C = rd_up(kl_div_upper(L, p, r) + w * (L(Fraction(1, 1) / s) - (1 - s) * (1 - r)), sc)
    must(w > 0 and C > 0, "initial w, C <= 0")
    # Independent verification of Lemma 3.3 Eq (3.6) scalar inequalities
    z = w * (1 - s) * (1 - r) / r
    must(L_ip + w * Lam + (s / (1 - s)) * z <= a, "initial scalar ineq 1 failed")
    must(kl_div_upper(L, p, r) + w * L(Fraction(1, 1) / s) - r * z <= C, "initial scalar ineq 2 failed")
    return w, a, b, C


def step_weight(L, sc: int, w: Fraction, A: Fraction, b: Fraction, C: Fraction,
                p: Fraction, x: Fraction, alpha: Fraction, theta: Fraction):
    """[Gu2026] Lemma 3.8 (One change of weight) + Padé seed for r."""
    must(0 < p < 1 and 0 < x < 1 and w > 0 and alpha >= 0 and theta >= 0, "step domain")
    L_ip = L(Fraction(1, 1) / p)
    h = (1 - x) / x
    L1 = L(Fraction(1, 1) / (1 - x))
    L2 = L(Fraction(1, 1) / x)
    z = h * (A - L_ip - w * L1)
    u = z / (1 - p)
    if u <= 0:
        r = Fraction(0)
    else:
        u2 = u * u
        v = p * (1680 * u + 40 * u2 * u)
        q_den = 1680 - 840 * u + 180 * u2 - 20 * u2 * u + u2 * u2
        must(v + q_den > 0, "step Pade denom <= 0")
        r = rd_down(v / (v + q_den), sc)
    must(0 <= r < 1, "step r out of [0,1)")
    D_pr = kl_div_upper(L, p, r)
    denom = L2 - theta - r * h * (alpha - L1)
    must(denom > 0, "step delta denom <= 0")
    delta = rd_down((C - D_pr - w * L2 + r * z) / denom, sc)
    must(delta > 0, "step delta <= 0")
    wn = w + delta
    An = A + delta * alpha
    Cn = C + delta * theta
    zn = h * (An - L_ip - wn * L1)
    # Verify BOTH Eq (3.11) hypotheses of Lemma 3.8
    must(Cn >= D_pr + wn * L2 - r * zn, "step Eq (3.11a) failed")
    must(r * zn <= wn * (1 - x) * (1 - r), "step Eq (3.11b) failed")
    A_up = rd_up(An, sc)
    C_up = rd_up(Cn, sc)
    must(L_ip + wn * L1 + (x / (1 - x)) * zn <= A_up, "step Eq (3.6a) failed")
    must(D_pr + wn * L2 - r * zn <= C_up, "step Eq (3.6b) failed")
    return wn, A_up, C_up


def run_H_chain(L, sc: int, a: Fraction, b: Fraction, s: Fraction, x_bar: Fraction, n: int):
    must(0 < s < x_bar < 1 and n >= 1, "run_H domain")
    rows_al: list[Fraction] = []
    rows_th: list[Fraction] = []
    rows_p: list[Fraction] = []
    mu_max = Fraction(0)
    for i in range(1, n + 1):
        xi = s + (x_bar - s) * Fraction(i, n)
        pi = 1 - xi
        w0, A, _, C = initial_pair_bound(L, sc, a, b, pi, s)
        w = w0
        for j in range(i - 1):
            must(rows_p[j] > pi, "run_H density monotonicity failed")
            w, A, C = step_weight(L, sc, w, A, b, C, pi, 1 - rows_p[j], rows_al[j], rows_th[j])
        al = rd_up(A / (1 + w), sc)
        th = rd_up((b + C) / (1 + w), sc)
        mu = 1 - w0 / (1 + w)
        must(0 < mu < 1 and al > 0 and th > 0, "run_H invalid output")
        rows_al.append(al)
        rows_th.append(th)
        rows_p.append(pi)
        if mu > mu_max:
            mu_max = mu
    return rows_al[-1], rows_th[-1], mu_max


def verify_c17a_cleanroom(cert: dict, run_diag: bool = True) -> dict:
    exact_keys(
        cert,
        {
            "schema", "constant", "claim", "target_base", "exact_exponent_c_star",
            "scale_15", "offdiag_anticycle", "diagonal_schedule", "upstream_theorem_basis",
        },
        "root",
    )
    must(cert["schema"] == "c17a_diagonal_ramsey_ub_exact_v1", "bad schema")
    must(cert["constant"] == "C_17a", "bad constant")
    sc = parse_i(cert["scale_15"], "scale_15")
    must(sc == 10**15, "scale_15 != 10^15")

    target_base = parse_q(cert["target_base"], "target_base")
    exp_c_star = parse_q(cert["exact_exponent_c_star"], "exact_exponent_c_star")
    must(target_base > 1 and exp_c_star > 0, "bad target/c_star")

    od = cert["offdiag_anticycle"]
    exact_keys(
        od,
        {
            "a_I", "b_I", "a_O", "b_O",
            "IO_s", "IO_x_bar", "IO_n",
            "IO_alpha_expected", "IO_theta_expected", "IO_L_inv_xbar_expected", "IO_mu_max",
            "OI_zeta_cut", "OI_sym_M", "OI_sym_step", "OI_sym_s_base", "OI_sym_s_slope",
            "OI_mu_max", "OI_intervals",
        },
        "offdiag_anticycle",
    )
    ds = cert["diagonal_schedule"]
    exact_keys(
        ds,
        {
            "grid_den", "i_start", "i_end", "s_c0", "s_c1", "s_c2", "s_gap",
            "expected_rows", "expected_weight_steps",
            "expected_final_w", "expected_final_A", "expected_final_C",
            "expected_alpha_end", "expected_theta_end",
        },
        "diagonal_schedule",
    )

    # Exact algebraic Lemma 3.6 tail bound: 2 * (3/5)^81 / (81 * (1 - 9/25)) < 1 / scale
    must(Fraction(2, 1) * (Fraction(3, 5) ** 81) * sc < Fraction(81 * 16, 25), "Lemma 3.6 tail inequality failed")

    L, memo = build_upper_log(sc)

    # Part 1: Off-diagonal anti-cycle I* <-> O*
    a_I = parse_q(od["a_I"], "a_I")
    b_I = parse_q(od["b_I"], "b_I")
    a_O = parse_q(od["a_O"], "a_O")
    b_O = parse_q(od["b_O"], "b_O")
    must(a_I > b_I > 0 and a_O > b_O > 0, "invalid a_I, b_I, a_O, b_O order")

    IO_s = parse_q(od["IO_s"], "IO_s")
    IO_xb = parse_q(od["IO_x_bar"], "IO_x_bar")
    IO_n = parse_i(od["IO_n"], "IO_n")
    al_IO, th_IO, mu_IO = run_H_chain(L, sc, a_I, b_I, IO_s, IO_xb, IO_n)
    L_inv_xb = L(Fraction(1, 1) / IO_xb)
    must(al_IO == parse_q(od["IO_alpha_expected"], "IO_alpha_expected"), "IO_alpha mismatch")
    must(th_IO == parse_q(od["IO_theta_expected"], "IO_theta_expected"), "IO_theta mismatch")
    must(L_inv_xb == parse_q(od["IO_L_inv_xbar_expected"], "IO_L_inv_xbar_expected"), "IO_L_inv_xbar mismatch")
    must(mu_IO == parse_q(od["IO_mu_max"], "IO_mu_max"), "IO_mu_max mismatch")
    must(al_IO <= b_O and th_IO <= a_O and L_inv_xb <= a_O and 0 < mu_IO < 1, "I* -> O* failed")

    zeta_cut = parse_q(od["OI_zeta_cut"], "OI_zeta_cut")
    must(0 < zeta_cut < 1, "zeta_cut out of (0,1)")
    # For zeta >= zeta_cut, O*(k,l) - I*(k,l) = ((a_O+b_O-a_I-b_I) - ((a_O-b_O)-(a_I-b_I))*zeta)*(k+l)/2 < 0
    c0 = (a_O + b_O) - (a_I + b_I)
    c1 = (a_O - b_O) - (a_I - b_I)
    must(c1 > 0 and c0 - c1 * zeta_cut < 0, "O* -> I* tail zeta >= zeta_cut dominance failed")

    M_sym = parse_i(od["OI_sym_M"], "OI_sym_M")
    step_sym = parse_q(od["OI_sym_step"], "OI_sym_step")
    s_b = parse_q(od["OI_sym_s_base"], "OI_sym_s_base")
    s_m = parse_q(od["OI_sym_s_slope"], "OI_sym_s_slope")
    must(M_sym >= 1 and step_sym > 0 and M_sym * step_sym < Fraction(1, 2), "bad sym grid")

    ps_s = [Fraction(1, 2) + (M_sym - k) * step_sym for k in range(2 * M_sym + 1)]
    al_s: list[Fraction] = []
    th_s: list[Fraction] = []
    mu_OI = Fraction(0)
    for i, pi in enumerate(ps_s):
        si = s_b + s_m * (pi - Fraction(1, 2))
        w0, A, _, C = initial_pair_bound(L, sc, a_O, b_O, pi, si)
        w = w0
        for j in range(i):
            xj = 1 - ps_s[j]
            if xj >= si + Fraction(1, 1000):
                must(ps_s[j] > pi, "sym density order failed")
                w, A, C = step_weight(L, sc, w, A, b_O, C, pi, xj, al_s[j], th_s[j])
        al = rd_up(A / (1 + w), sc)
        th = rd_up((b_O + C) / (1 + w), sc)
        mu = 1 - w0 / (1 + w)
        must(0 < mu < 1 and al > 0 and th > 0, "sym row invalid")
        al_s.append(al)
        th_s.append(th)
        if mu > mu_OI:
            mu_OI = mu
    must(mu_OI == parse_q(od["OI_mu_max"], "OI_mu_max") and 0 < mu_OI < 1, "OI_mu_max invalid")

    ivs = od["OI_intervals"]
    must(isinstance(ivs, list) and len(ivs) >= 1, "OI_intervals empty")
    cursor = Fraction(0)
    for idx, item in enumerate(ivs):
        must(isinstance(item, list) and len(item) == 3, f"OI_intervals[{idx}] bad shape")
        y0 = parse_q(item[0], f"iv[{idx}].y0")
        y1 = parse_q(item[1], f"iv[{idx}].y1")
        rk = parse_i(item[2], f"iv[{idx}].rk")
        must(y0 == cursor, f"gap/overlap at iv[{idx}]: expected {cursor}, got {y0}")
        must(y1 > y0, f"nonpositive width at iv[{idx}]")
        must(M_sym <= rk <= 2 * M_sym, f"rk out of range at iv[{idx}]")
        rk_sym = 2 * M_sym - rk
        must(ps_s[rk] + ps_s[rk_sym] == 1, "complementary density sum != 1")
        A1, B1 = al_s[rk], th_s[rk]
        A2, B2 = al_s[rk_sym], th_s[rk_sym]
        # Affine dominance on [y0, y1] holds iff it holds at BOTH endpoints y0 and y1
        for y in (y0, y1):
            rhs = a_I * (1 - y) + b_I * (1 + y)
            must(A1 * (1 - y) + B1 * (1 + y) <= rhs, f"red-branch dominance failed at iv[{idx}] y={y}")
            must(A2 * (1 + y) + B2 * (1 - y) <= rhs, f"blue-branch dominance failed at iv[{idx}] y={y}")
        cursor = y1
    must(cursor == zeta_cut, f"OI_intervals stopped at {cursor} != {zeta_cut}")
    mu_overall = max(mu_IO, mu_OI)
    must(0 < mu_overall < 1, "contraction factor >= 1")

    if not run_diag:
        return {"anticycle_only": "PASS", "mu_overall": f"{mu_overall.numerator}/{mu_overall.denominator}"}

    # Part 2: Full 961-row diagonal recursion up to p = 1/2
    grid_den = parse_i(ds["grid_den"], "grid_den")
    i_start = parse_i(ds["i_start"], "i_start")
    i_end = parse_i(ds["i_end"], "i_end")
    must(grid_den >= 2 and 0 < i_start < i_end and 2 * i_end == grid_den, "bad diagonal grid / p != 1/2")
    s_c0 = parse_q(ds["s_c0"], "s_c0")
    s_c1 = parse_q(ds["s_c1"], "s_c1")
    s_c2 = parse_q(ds["s_c2"], "s_c2")
    s_gap = parse_q(ds["s_gap"], "s_gap")
    must(s_gap > 0, "s_gap <= 0")

    al_d: dict[int, Fraction] = {}
    th_d: dict[int, Fraction] = {}
    steps = 0
    end_vals = None
    for i in range(i_start, i_end + 1):
        pi = 1 - Fraction(i, grid_den)
        dp = pi - Fraction(1, 2)
        si = s_c0 + s_c1 * dp + s_c2 * dp * dp
        w0, A, _, C = initial_pair_bound(L, sc, a_O, b_O, pi, si)
        w = w0
        for j in range(i_start, i):
            xj = Fraction(j, grid_den)
            if xj >= si + s_gap:
                w, A, C = step_weight(L, sc, w, A, b_O, C, pi, xj, al_d[j], th_d[j])
                steps += 1
        al = rd_up(A / (1 + w), sc)
        th = rd_up((b_O + C) / (1 + w), sc)
        mu = 1 - w0 / (1 + w)
        must(0 < mu < 1 and al > 0 and th > 0, f"diag row {i} invalid")
        al_d[i] = al
        th_d[i] = th
        if i == i_end:
            end_vals = (w, A, C, al, th)

    must(end_vals is not None, "missing terminal row")
    w_f, A_f, C_f, a_end, t_end = end_vals
    c_star = a_end + t_end
    must(i_end - i_start + 1 == parse_i(ds["expected_rows"], "expected_rows"), "rows mismatch")
    must(steps == parse_i(ds["expected_weight_steps"], "expected_weight_steps"), "steps mismatch")
    must(w_f == parse_q(ds["expected_final_w"], "expected_final_w"), "final_w mismatch")
    must(A_f == parse_q(ds["expected_final_A"], "expected_final_A"), "final_A mismatch")
    must(C_f == parse_q(ds["expected_final_C"], "expected_final_C"), "final_C mismatch")
    must(a_end == parse_q(ds["expected_alpha_end"], "expected_alpha_end"), "alpha_end mismatch")
    must(t_end == parse_q(ds["expected_theta_end"], "expected_theta_end"), "theta_end mismatch")
    must(c_star == exp_c_star, "c_star mismatch")

    # Part 3: Independent mpmath.iv (dps=120) outward interval certification of L(t) >= ln(t) & exp(c*) < target
    iv.dps = 120
    # Audit max bit-length of ALL cached rational arguments t and outputs L_val
    max_t_bits = 0
    max_L_bits = 0
    for t_arg, l_out in memo.items():
        tb = max(t_arg.numerator.bit_length(), t_arg.denominator.bit_length())
        lb = max(l_out.numerator.bit_length(), l_out.denominator.bit_length())
        if tb > max_t_bits:
            max_t_bits = tb
        if lb > max_L_bits:
            max_L_bits = lb

    # Audit extrema + 4,096 deterministic strided cached L(t) arguments directly via mpmath.iv.log
    items = sorted(memo.items(), key=lambda kv: kv[0])
    idxs = set(range(min(128, len(items)))) | set(range(max(0, len(items) - 128), len(items)))
    stride = max(1, len(items) // 3840)
    for pos in range(0, len(items), stride):
        idxs.add(pos)
    audited = 0
    for pos in sorted(idxs):
        t_arg, l_out = items[pos]
        ln_iv = iv.log(frac_to_iv(t_arg))
        l_iv = frac_to_iv(l_out)
        must(l_iv.a >= ln_iv.b, f"mpmath.iv caught L({t_arg}) < ln({t_arg})")
        audited += 1

    # Certify exp(c*) < target_base both via rational L and via 120-digit mpmath.iv.exp!
    must(c_star < -L(Fraction(1, 1) / target_base), "rational log bound c_star < -L(1/target) failed")
    exp_iv = iv.exp(frac_to_iv(c_star))
    tgt_iv = frac_to_iv(target_base)
    must(exp_iv.b < tgt_iv.a, f"mpmath.iv rejected exp(c_star) < target_base")

    # Extract exact 60-digit floor(lo) and ceil(hi) from 120-digit mpmath.iv via exact binary _mpi_ tuples
    def mpi_tup_to_frac(tup) -> Fraction:
        sign, man, exp, _ = tup
        must(isinstance(exp, int), "non-finite mpf")
        v = -man if sign else man
        return Fraction(v << exp, 1) if exp >= 0 else Fraction(v, 1 << (-exp))

    exp_lo_q = mpi_tup_to_frac(exp_iv._mpi_[0])
    exp_hi_q = mpi_tup_to_frac(exp_iv._mpi_[1])
    sc60 = 10**60
    lo_60 = (exp_lo_q.numerator * sc60) // exp_lo_q.denominator
    hi_60_int = -((-exp_hi_q.numerator * sc60) // exp_hi_q.denominator)
    d60_lo = f"{lo_60 // sc60}.{lo_60 % sc60:060d}"
    d60_hi = f"{hi_60_int // sc60}.{hi_60_int % sc60:060d}"

    return {
        "engine": "Ref14_CleanRoom_Engine3_C17a_mpmath_iv120",
        "status": "CERTIFIED_PASS",
        "anticycle_intervals": len(ivs),
        "mu_overall": f"{mu_overall.numerator}/{mu_overall.denominator}",
        "diagonal_rows": i_end - i_start + 1,
        "diagonal_weight_steps": steps,
        "c_star": f"{c_star.numerator}/{c_star.denominator}",
        "target_base": f"{target_base.numerator}/{target_base.denominator}",
        "exp_c_star_60d_lo": d60_lo,
        "exp_c_star_60d_hi": d60_hi,
        "total_cached_L_args": len(memo),
        "mpmath_iv_L_args_audited": audited,
        "max_L_arg_bitlen": max_t_bits,
        "max_L_val_bitlen": max_L_bits,
    }


def main() -> None:
    t0 = time.monotonic_ns()
    here = Path(__file__).resolve().parent
    cert_path = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else (here.parent / "c17a_ub" / "c17a_ub_cert.json")
    raw = cert_path.read_bytes()
    cert = json.loads(raw.decode("utf-8"), parse_float=reject_float)
    res = verify_c17a_cleanroom(cert, run_diag=True)
    res["cert_sha256"] = hashlib.sha256(raw).hexdigest()
    res["elapsed_ms"] = (time.monotonic_ns() - t0) // 1_000_000
    print(json.dumps(res, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
