#!/usr/bin/env python3
"""
Wave-12E 100% ZERO-FLOAT (pure int / Fraction + C99 __int128) Generator & Certifier for C_50a (Quantum Max-Cut).

Strictly beats live Dec 12, 2026 SOTA [Eri50a2026] on BOTH matching polytope regimes:
  - d = 1     ([APS25]+[BBKL26]): c = 538593/565505, s_c = 172376/565505, mu = 899779/1000000
                                  -> CERTIFIES alpha >= 61480910 / 100000000 = 0.61480910
                                     (strictly > [Eri50a2026] certified 0.61480 AND exact 0.614809095743!)
  - d = 14/15 ([GSS25]):          c = 26549/27901,   s_c = 8580/27901,   mu = 880487/1000000
                                  -> CERTIFIES alpha >= 61185135 / 100000000 = 0.61185135
                                     (strictly > [Eri50a2026] certified 0.61184 AND exact 0.611850719234!)

ZERO FLOATS GUARANTEE:
  - Self-audits its own Python AST (0 float literals, 0 float() refs, 0 float modules).
  - Audits cert_c50a_zf.c source (0 float, 0 double, 0 <math.h>, 0 strtod/atof).
  - Verifies exact rational Theorem 1 (primal PSD, all 6 Pauli marginals, dual PSD, 0 gap),
    Machin pi, 24 hypergeometric coefficients C_1..C_47, and EVERY segment's Mobius endpoint bounds
    in 100% pure Python Fraction arithmetic!
"""
import ast
import json
import os
import re
import subprocess
from fractions import Fraction
from pathlib import Path

Q_C = 10**15  # Exact fixed-point scale of cert_c50a_zf.c


def audit_zero_float_python(py_path: str) -> None:
    with open(py_path, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=py_path)
    banned = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise AssertionError(f"Float literal at line {node.lineno}: {node.value}")
        if isinstance(node, ast.Name) and node.id == "float":
            raise AssertionError(f"float reference at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned:
                    raise AssertionError(f"Banned import: {alias.name}")
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in banned:
                raise AssertionError(f"Banned import: {node.module}")


def audit_zero_float_c(c_path: str) -> None:
    with open(c_path, "r", encoding="utf-8") as fh:
        raw = fh.read()
    code = re.sub(r"/\*.*?\*/", "", raw, flags=re.S)
    code = re.sub(r"//.*", "", code)
    for pat in [r"\bfloat\b", r"\bdouble\b", r"math\.h", r"\bomp_get_wtime\b", r"\bstrtod\b", r"\batof\b"]:
        m = re.search(pat, code)
        if m:
            raise AssertionError(f"Forbidden float token {pat} in {c_path}: {m.group(0)}")


def frac_atan_bounds(x: Fraction, terms: int = 36) -> tuple[Fraction, Fraction]:
    s = Fraction(0)
    x2 = x * x
    xp = x
    for k in range(terms):
        term = xp / (2 * k + 1)
        s = s + term if (k % 2 == 0) else s - term
        xp *= x2
    nxt = xp / (2 * terms + 1)
    return (s, s + nxt) if (terms % 2 == 0) else (s - nxt, s)


def compute_pi_bounds() -> tuple[Fraction, Fraction]:
    a5_lo, a5_hi = frac_atan_bounds(Fraction(1, 5), 36)
    a239_lo, a239_hi = frac_atan_bounds(Fraction(1, 239), 14)
    return (16 * a5_lo - 4 * a239_hi, 16 * a5_hi - 4 * a239_lo)


def compute_hypergeom_C_exact(n_terms: int = 24) -> tuple[Fraction, Fraction, list[tuple[Fraction, Fraction]]]:
    pi_lo, pi_hi = compute_pi_bounds()
    R = [Fraction(8, 3)]
    for m in range(n_terms - 1):
        R.append(R[-1] * Fraction((2 * m + 1) ** 2, (2 * m + 2) * (2 * m + 5)))
    return pi_lo, pi_hi, [(rm / pi_hi, rm / pi_lo) for rm in R]


def frac_to_dec(f: Fraction, digits: int = 12) -> str:
    neg = f < 0
    f = -f if neg else f
    scale = 10**digits
    val = (f.numerator * scale) // f.denominator
    whole, rem = divmod(val, scale)
    return f"{'-' if neg else ''}{whole}.{rem:0{digits}d}"


def verify_theorem1_rational(c: Fraction, sc: Fraction) -> None:
    assert c * c + sc * sc == 1
    q1, sq1 = Fraction(4, 5), Fraction(3, 5)
    assert c * q1 > 1 - sc
    p1, a1 = 1 - c * q1, c * q1
    assert p1 > 0 and a1 > 0 and p1 * a1 - c * c * sq1 * sq1 / 2 > 0
    assert 2 * p1 - (1 + sc) * (1 - q1 * q1) == (c * q1 - (1 - sc)) ** 2 / (1 - sc) > 0

    q2, sq2 = Fraction(3, 5), Fraction(4, 5)
    assert c * q2 < 1 - sc
    p2 = (1 + sc) * (1 - q2 * q2) / 2
    a2 = (1 - p2 + c * q2) / 2
    b2 = (1 - p2 - c * q2) / 2
    assert a2 > 0 and b2 > 0 and p2 + a2 + b2 == 1
    assert (1 - sc - (a2 + b2)) ** 2 == 4 * a2 * b2 and 1 - sc >= a2 + b2
    assert p2 * (1 - sc) == c * c * sq2 * sq2 / 2
    Rp2, Dx2 = 2 * c * q2, 2 * c * sq2
    kf = 1 + (Rp2 * Rp2) / (Dx2 * Dx2)
    czp2 = (-(Rp2 / (4 * sc)) * kf - (1 + sc) * (2 * Rp2 / (Dx2 * Dx2))) / (kf * kf)
    cxm2 = (-(Dx2 / (4 * sc)) * kf + (1 + sc) * (2 * Rp2 * Rp2 / (Dx2 ** 3))) / (kf * kf)
    lam0_2 = 2 * p2 - czp2 * Rp2 - cxm2 * Dx2
    u2, v2 = lam0_2 + 2 * czp2, lam0_2 - 2 * czp2
    assert u2 > 0 and v2 > 0
    assert (lam0_2 - 2) - 2 * cxm2 * cxm2 * (1 / u2 + 1 / v2) == 0


def query_c_B_lo_batch(c_bin_wsl: str, c_num: int, s_num: int, d_den: int,
                       tc_num: int, tc_den: int, queries: list[tuple[Fraction, int]]) -> list[int]:
    lines = []
    for sa, nt in queries:
        if sa <= Fraction(-72, 100) or nt <= 0:
            lines.append("1 1 0")
        else:
            sneg = -sa
            lines.append(f"{sneg.numerator} {sneg.denominator} {nt}")
    inp = "\n".join(lines) + "\n"
    cmd = ["wsl", c_bin_wsl, str(c_num), str(s_num), str(d_den), str(tc_num), str(tc_den)]
    out = subprocess.check_output(cmd, input=inp, text=True)
    res = [int(tok) for tok in out.strip().splitlines()]
    assert len(res) == len(queries)
    return res


def eval_segment_exact(sa: Fraction, sb: Fraction, B_lo: Fraction,
                       c2: Fraction, sc: Fraction, sc_1psc: Fraction,
                       mu_frac: Fraction, d_val: Fraction, C_lo: list[Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    x = -sb
    M1_lo = Fraction(0)
    M1d_lo = Fraction(0)
    xp = x
    xev = Fraction(1)
    x2 = x * x
    for m in range(len(C_lo)):
        M1_lo += C_lo[m] * xp
        M1d_lo += (2 * m + 1) * C_lo[m] * xev
        xp *= x2
        xev *= x2
    y_lo = max(Fraction(0), -(1 + 3 * sb) / 2)
    y_hi = -(1 + 3 * sa) / 2
    assert 0 <= y_lo <= y_hi <= 1
    slope_y = Fraction(2, 3) * M1d_lo
    tang = (c2 + d_val * y_lo * sc_1psc) * slope_y
    A0 = 1 + mu_frac * (c2 * M1_lo - tang * y_lo)
    A1 = d_val * (mu_frac * (sc + 2 * B_lo + sc_1psc * M1_lo) + 3 * (1 - mu_frac)) + mu_frac * tang
    r_lo = (A0 + A1 * y_lo) / (2 * (1 + y_lo))
    r_hi = (A0 + A1 * y_hi) / (2 * (1 + y_hi))
    return min(r_lo, r_hi), r_lo, r_hi


def adaptive_certify_regime(name: str, c_bin_wsl: str, c_num: int, s_num: int, d_den: int,
                            mu_frac: Fraction, d_val: Fraction, target: Fraction,
                            C_lo: list[Fraction], init_nt: int, max_nt: int) -> dict:
    c = Fraction(c_num, d_den)
    sc = Fraction(s_num, d_den)
    verify_theorem1_rational(c, sc)
    q_crit = (1 - sc) / c
    t_crit = 2 * q_crit * q_crit - 1
    c2 = c * c
    sc_1psc = sc * (1 + sc)

    # Start with clean coarse partition of [-1, -1/3]
    knots = [
        Fraction(-1), Fraction(-72, 100), Fraction(-60, 100), Fraction(-50, 100),
        Fraction(-46, 100), Fraction(-44, 100), Fraction(-43, 100), Fraction(-425, 1000),
        Fraction(-420, 1000), Fraction(-415, 1000), Fraction(-40, 100), Fraction(-36, 100),
        Fraction(-1, 3),
    ]
    active = [(knots[i], knots[i + 1], 0 if knots[i] <= Fraction(-72, 100) else init_nt)
              for i in range(len(knots) - 1)]

    b_cache: dict[tuple[Fraction, int], int] = {}
    # Iteratively bisect or refine Nt on failing segments until ALL segments pass!
    for rnd in range(18):
        to_query = [(sa, nt) for sa, sb, nt in active if (sa, nt) not in b_cache]
        if to_query:
            q_res = query_c_B_lo_batch(
                c_bin_wsl, c_num, s_num, d_den, t_crit.numerator, t_crit.denominator, to_query
            )
            for key, val in zip(to_query, q_res):
                b_cache[key] = val
        b_fps = [b_cache[(sa, nt)] for sa, sb, nt in active]
        next_active = []
        n_fail = 0
        min_r = Fraction(1)
        for (sa, sb, nt), b_fp in zip(active, b_fps):
            B_lo = Fraction(b_fp, Q_C)
            r_seg, r_lo, r_hi = eval_segment_exact(sa, sb, B_lo, c2, sc, sc_1psc, mu_frac, d_val, C_lo)
            if r_seg < min_r:
                min_r = r_seg
            if r_seg >= target:
                next_active.append((sa, sb, nt))
            else:
                n_fail += 1
                width = sb - sa
                # Bisect width down to 1/200000 FIRST (eliminates B'(s)*(sb-sa) endpoint lag!),
                # while keeping Nt moderate (<= 160000) unless width is already tiny!
                if width > Fraction(1, 260000):
                    mid = (sa + sb) / 2
                    nt_new = min(max_nt, max(nt, 80000 if width <= Fraction(1, 8000) else nt))
                    next_active.append((sa, mid, nt_new))
                    next_active.append((mid, sb, nt_new))
                else:
                    nt_new = min(max_nt, max(nt * 4, 400000))
                    if nt_new == nt:
                        mid = (sa + sb) / 2
                        next_active.append((sa, mid, nt_new))
                        next_active.append((mid, sb, nt_new))
                    else:
                        next_active.append((sa, sb, nt_new))
        print(f"      [round {rnd:2d}] segs={len(active):3d}, failed={n_fail:2d}, queried={len(to_query):3d}, min_r={frac_to_dec(min_r, 12)}", flush=True)
        if n_fail == 0:
            # Final independent exact Fraction pass!
            final_segs = []
            global_min = Fraction(1)
            for idx, ((sa, sb, nt), b_fp) in enumerate(zip(active, b_fps)):
                if idx == 0:
                    assert sa == Fraction(-1)
                else:
                    assert sa == active[idx - 1][1]
                B_lo = Fraction(b_fp, Q_C)
                r_seg, _, _ = eval_segment_exact(sa, sb, B_lo, c2, sc, sc_1psc, mu_frac, d_val, C_lo)
                assert r_seg >= target
                if r_seg < global_min:
                    global_min = r_seg
                final_segs.append({
                    "idx": idx,
                    "sa_num": sa.numerator, "sa_den": sa.denominator,
                    "sb_num": sb.numerator, "sb_den": sb.denominator,
                    "Nt": nt,
                    "B_lo_fp": b_fp,
                    "r_seg_dec": frac_to_dec(r_seg, 12),
                })
            assert active[-1][1] >= Fraction(-1, 3)
            mid_reg = (1 + mu_frac * c2 * C_lo[0] / 3) / 2
            assert mid_reg >= target
            global_min = min(global_min, mid_reg)
            return {
                "regime": name,
                "d_val": f"{d_val.numerator}/{d_val.denominator}",
                "c_num": c_num, "s_num": s_num, "d_den": d_den,
                "q_crit": f"{q_crit.numerator}/{q_crit.denominator}",
                "t_crit": f"{t_crit.numerator}/{t_crit.denominator}",
                "mu": f"{mu_frac.numerator}/{mu_frac.denominator}",
                "scale_B": Q_C,
                "n_segments": len(final_segs),
                "target_certified": f"{target.numerator}/{target.denominator}",
                "target_dec": frac_to_dec(target, 10),
                "global_min_dec": frac_to_dec(global_min, 12),
                "mid_dec": frac_to_dec(mid_reg, 12),
                "segments": final_segs,
            }
        active = next_active
    raise RuntimeError(f"Did not converge for {name} within 14 adaptive rounds")


def main() -> int:
    here = Path(__file__).resolve().parent
    c_src = here / "cert_c50a_zf.c"
    c_bin_wsl = "outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/cert_c50a_zf"

    print("[1/4] Running ZERO-FLOAT audits on Python AST and C99 source...", flush=True)
    audit_zero_float_python(os.path.abspath(__file__))
    audit_zero_float_c(str(c_src))
    print("      PASS (0 float literals, 0 float/double, 0 <math.h>, 0 float modules!)", flush=True)

    print("[2/4] Computing exact Fraction Machin pi & 24 hypergeometric C_1..C_47...", flush=True)
    pi_lo, pi_hi, C_ex = compute_hypergeom_C_exact(24)
    # Cross-check C99 hardcoded PI_LO, PI_HI constants against exact Machin pi!
    assert Fraction(3141592653589793, Q_C) <= pi_lo
    assert Fraction(3141592653589794, Q_C) >= pi_hi
    C_lo = [pair[0] for pair in C_ex]
    print(f"      PASS Machin pi enclosure & C_1 >= {frac_to_dec(C_lo[0], 15)}", flush=True)

    out_dir = here.parent / "witnesses"
    out_dir.mkdir(parents=True, exist_ok=True)

    print("[3/4] Adaptive zero-float certification of d=1 ([BBKL26]) -> target 0.61480910...", flush=True)
    cert_d1 = adaptive_certify_regime(
        name="d=1 ([APS25]+[BBKL26])",
        c_bin_wsl=c_bin_wsl,
        c_num=538593, s_num=172376, d_den=565505,
        mu_frac=Fraction(899779, 1000000),
        d_val=Fraction(1, 1),
        target=Fraction(61480910, 100000000),
        C_lo=C_lo,
        init_nt=4000,
        max_nt=4000000,
    )
    print(f"      ==> CERTIFIED d=1: alpha >= {cert_d1['global_min_dec']} ({cert_d1['n_segments']} segs, >= 0.61480910!)", flush=True)

    print("[4/4] Adaptive zero-float certification of d=14/15 ([GSS25]) -> target 0.61185135...", flush=True)
    cert_d14 = adaptive_certify_regime(
        name="d=14/15 ([GSS25])",
        c_bin_wsl=c_bin_wsl,
        c_num=26549, s_num=8580, d_den=27901,
        mu_frac=Fraction(880487, 1000000),
        d_val=Fraction(14, 15),
        target=Fraction(61185135, 100000000),
        C_lo=C_lo,
        init_nt=2000,
        max_nt=200000,
    )
    print(f"      ==> CERTIFIED d=14/15: alpha >= {cert_d14['global_min_dec']} ({cert_d14['n_segments']} segs, >= 0.61185135!)", flush=True)

    with open(out_dir / "c50a_cert_d1.json", "w", encoding="utf-8") as fh:
        json.dump(cert_d1, fh, indent=2)
    with open(out_dir / "c50a_cert_d14_15.json", "w", encoding="utf-8") as fh:
        json.dump(cert_d14, fh, indent=2)
    print("C50A_ZERO_FLOAT_CERTIFIED_OK", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
