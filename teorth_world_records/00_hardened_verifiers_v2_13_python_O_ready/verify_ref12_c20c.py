#!/usr/bin/env python3
"""Referee #12 COMPLETELY INDEPENDENT verifier for WR-45 (C_20c UB, K=8 Buser transfer).

Independent design choices (zero shared code/math path with Hunter Alpha):
- Outward-rounded 128-bit dyadic fixed-point arithmetic (base 2^128 vs Hunter Alpha's base 10^14).
- Størmer pi identity: pi = 24*atan(1/8) + 8*atan(1/57) + 4*atan(1/239) (vs Machin).
- Degree 15/16 alternating Taylor for exp(-y) after halving to y <= 2^-10.
- Grid-FREE adaptive bisection over [1, U_max] using outward dyadic interval evaluation of
  min(Phi(L), Phi(R)) - sup_{[L,R]}(Phi'')_+ * (R-L)^2 / 8, completely ignoring cert['grid'].
- Also independently checks cert['grid'], witnesses, and all 3 derived headline bounds
  (universal < 2.5188, [BK2026] < 7.9354, cond. KLS14 < 5.8981).
- Zero floats, zero assert statements.
"""
from __future__ import annotations

import json
import sys
import math
from fractions import Fraction
from pathlib import Path

PREC = 128
ONE = 1 << PREC


def fail(msg: str) -> None:
    raise ValueError(f"[REF12-C20C REJECT] {msg}")


def cdiv(a: int, b: int) -> int:
    if b <= 0:
        fail("nonpositive denominator")
    return -((-a) // b)


def rat_to_iv(q: Fraction) -> tuple[int, int]:
    n = q.numerator << PREC
    d = q.denominator
    return n // d, cdiv(n, d)


def iv_add(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return a[0] + b[0], a[1] + b[1]


def iv_mul_nonneg(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    if a[0] < 0 or b[0] < 0:
        fail("iv_mul_nonneg negative input")
    return (a[0] * b[0]) >> PREC, cdiv(a[1] * b[1], ONE)


def iv_div_pos(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    if a[0] < 0 or b[0] <= 0:
        fail("iv_div_pos domain")
    return (a[0] << PREC) // b[1], cdiv(a[1] << PREC, b[0])


def iv_sqrt_pos(a: tuple[int, int]) -> tuple[int, int]:
    if a[0] < 0:
        fail("iv_sqrt_pos domain")
    lo = math.isqrt(a[0] << PREC)
    hi_in = a[1] << PREC
    hi = math.isqrt(hi_in)
    if hi * hi < hi_in:
        hi += 1
    return lo, hi


def stormer_pi_iv() -> tuple[int, int]:
    def atan_inv(m: int, pairs: int) -> tuple[int, int]:
        m2 = m * m
        pw = m
        s_lo = Fraction(0, 1)
        for k in range(2 * pairs):
            term = Fraction(1, (2 * k + 1) * pw)
            s_lo = s_lo + term if (k % 2 == 0) else s_lo - term
            pw *= m2
        s_hi = s_lo + Fraction(1, (4 * pairs + 1) * pw)
        return (s_lo.numerator << PREC) // s_lo.denominator, cdiv(s_hi.numerator << PREC, s_hi.denominator)

    a8 = atan_inv(8, 25)
    a57 = atan_inv(57, 14)
    a239 = atan_inv(239, 10)
    return (
        24 * a8[0] + 8 * a57[0] + 4 * a239[0],
        24 * a8[1] + 8 * a57[1] + 4 * a239[1],
    )


def exp_neg_iv(x: Fraction) -> tuple[int, int]:
    if x < 0:
        fail("exp_neg_iv requires x >= 0")
    if x == 0:
        return ONE, ONE
    num, den = x.numerator, x.denominator
    r = 0
    while (num << 10) > den:
        den <<= 1
        r += 1
    y = Fraction(num, den)
    term = Fraction(1, 1)
    s15 = Fraction(1, 1)
    for k in range(1, 16):
        term = -term * y / k
        s15 += term
    s16 = s15 + (-term * y / 16)
    lo = max(0, (s15.numerator << PREC) // s15.denominator)
    hi = min(ONE, cdiv(s16.numerator << PREC, s16.denominator))
    for _ in range(r):
        lo = (lo * lo) >> PREC
        hi = cdiv(hi * hi, ONE)
    if not (0 <= lo <= hi <= ONE):
        fail("exp_neg_iv invalid enclosure")
    return lo, hi


def parse_rat(pair: object, name: str) -> Fraction:
    if not (isinstance(pair, list) and len(pair) == 2):
        fail(f"{name}: bad rat pair")
    n, d = pair
    if isinstance(n, bool) or isinstance(d, bool) or not (isinstance(n, int) and isinstance(d, int)) or d <= 0:
        fail(f"{name}: bad int entries")
    return Fraction(n, d)


def reject_float(s: str):
    fail(f"JSON float forbidden: {s}")


def format_iv(iv: tuple[int, int], digits: int = 12) -> tuple[str, str]:
    scale = 10 ** digits
    lo_d = (iv[0] * scale) >> PREC
    hi_d = cdiv(iv[1] * scale, ONE)
    def fmt(v: int) -> str:
        return f"{v // scale}.{v % scale:0{digits}d}"
    return fmt(lo_d), fmt(hi_d)


def phi_point_lb_dyadic(u: Fraction, w0_iv: tuple[int, int], a: Fraction, atoms: list[tuple[Fraction, Fraction]]) -> int:
    _, exp_au_hi = exp_neg_iv(a * u)
    total = (w0_iv[0] * (ONE - exp_au_hi)) >> PREC
    for s_k, c_k in atoms:
        exp_su_lo, _ = exp_neg_iv(s_k * u)
        cu_lo, _ = rat_to_iv(c_k * u)
        total += (cu_lo * exp_su_lo) >> PREC
    return total


def phi_interval_lb_dyadic(L: Fraction, R: Fraction, w0_iv: tuple[int, int], a: Fraction, atoms: list[tuple[Fraction, Fraction]]) -> int:
    """Outward 128-bit dyadic lower bound on min_{u in [L,R]} Phi_w(u) via secant curvature."""
    pL = phi_point_lb_dyadic(L, w0_iv, a, atoms)
    pR = phi_point_lb_dyadic(R, w0_iv, a, atoms)
    # Phi''(u) = -w0*a^2*e^{-au} + sum c_k*s_k*(s_k*u - 2)*e^{-s_k*u}
    # Bound positive part on [L, R]
    m_hi = 0
    for s_k, c_k in atoms:
        diff = s_k * R - 2
        if diff > 0:
            _, exp_sL_hi = exp_neg_iv(s_k * L)
            _, coeff_hi = rat_to_iv(c_k * s_k * diff)
            m_hi += cdiv(coeff_hi * exp_sL_hi, ONE)
    w = R - L
    _, w2_8_hi = rat_to_iv((w * w) / 8)
    pen_hi = cdiv(m_hi * w2_8_hi, ONE)
    return min(pL, pR) - pen_hi


def verify_c20c_independent(cert: dict) -> dict:
    w0 = parse_rat(cert.get("w0"), "w0")
    a = parse_rat(cert.get("a"), "a")
    if not (w0 > 1 and a > 0):
        fail("w0 <= 1 or a <= 0")
    atoms_raw = cert.get("atoms")
    if not (isinstance(atoms_raw, list) and len(atoms_raw) >= 1):
        fail("atoms empty")
    atoms = []
    for i, ad in enumerate(atoms_raw):
        if not isinstance(ad, dict):
            fail(f"atom[{i}] not dict")
        s_k = parse_rat(ad.get("s"), f"atom[{i}].s")
        c_k = parse_rat(ad.get("c"), f"atom[{i}].c")
        if not (s_k > 0 and c_k > 0):
            fail(f"atom[{i}] nonpositive")
        atoms.append((s_k, c_k))

    # Verify witnesses in certificate independently
    scale = cert.get("scale")
    if isinstance(scale, bool) or not isinstance(scale, int) or scale < 10**10:
        fail("invalid scale")
    sqrt_a_fp = cert.get("sqrt_a_ub_fp")
    if isinstance(sqrt_a_fp, bool) or not isinstance(sqrt_a_fp, int) or sqrt_a_fp <= 0:
        fail("invalid sqrt_a_ub_fp")
    if not (a.numerator * scale * scale <= sqrt_a_fp * sqrt_a_fp * a.denominator):
        fail("sqrt_a_ub_fp witness false")
    for i, ad in enumerate(atoms_raw):
        inv_fp = ad.get("inv_sqrt_s_ub_fp")
        if isinstance(inv_fp, bool) or not isinstance(inv_fp, int) or inv_fp <= 0:
            fail(f"atom[{i}] invalid inv_sqrt_s_ub_fp")
        s_k = atoms[i][0]
        if not (scale * scale * s_k.denominator <= inv_fp * inv_fp * s_k.numerator):
            fail(f"atom[{i}] inv_sqrt_s_ub_fp witness false")

    # Independent Størmer pi check
    pi_iv = stormer_pi_iv()
    pi_lb_cert = parse_rat(cert.get("pi_lb"), "pi_lb")
    if not (rat_to_iv(pi_lb_cert)[1] < pi_iv[0]):
        fail("cert pi_lb not strictly below independent Størmer pi lower bound")

    # Tail check u >= U_max
    U_max = cert.get("U_max")
    if isinstance(U_max, bool) or not isinstance(U_max, int) or U_max <= 1:
        fail("invalid U_max")
    w0_iv = rat_to_iv(w0)
    _, exp_tail_hi = exp_neg_iv(a * Fraction(U_max, 1))
    tail_lo = (w0_iv[0] * (ONE - exp_tail_hi)) >> PREC
    if tail_lo < ONE:
        fail(f"tail check failed at U_max={U_max}")

    # Route 1: Completely GRID-FREE adaptive bisection over [1, U_max] in 128-bit dyadic arithmetic
    stack: list[tuple[Fraction, Fraction, int]] = [(Fraction(1, 1), Fraction(U_max, 1), 0)]
    leaves = 0
    min_leaf_lo = tail_lo
    worst_interval = None
    while stack:
        L, R, depth = stack.pop()
        lb = phi_interval_lb_dyadic(L, R, w0_iv, a, atoms)
        if lb >= ONE:
            leaves += 1
            if lb < min_leaf_lo:
                min_leaf_lo = lb
                worst_interval = (str(L), str(R))
            continue
        if depth >= 26 or leaves + len(stack) > 20000:
            fail(f"Grid-free Phi_w(u) >= 1 NOT certified on [{L}, {R}] (depth={depth})")
        mid = (L + R) / 2
        stack.append((mid, R, depth + 1))
        stack.append((L, mid, depth + 1))

    # Route 2: Also verify cert['grid'] itself is valid, contiguous, strictly increasing, and certified
    raw_grid = cert.get("grid")
    if not (isinstance(raw_grid, list) and len(raw_grid) >= 2):
        fail("bad grid")
    grid = [parse_rat(pt, f"grid[{i}]") for i, pt in enumerate(raw_grid)]
    if grid[0] != Fraction(1, 1) or grid[-1] != Fraction(U_max, 1):
        fail("grid endpoints invalid")
    for j in range(len(grid) - 1):
        if not (grid[j] < grid[j + 1]):
            fail(f"grid non-increasing at {j}")
        if phi_interval_lb_dyadic(grid[j], grid[j + 1], w0_iv, a, atoms) < ONE:
            fail(f"cert grid interval {j} failed independent dyadic check")

    # Independent I(w) in 128-bit outward dyadic arithmetic
    I_iv = iv_mul_nonneg(rat_to_iv(2 * w0), iv_sqrt_pos(rat_to_iv(a)))
    for s_k, c_k in atoms:
        inv_sqrt_s_iv = iv_div_pos((ONE, ONE), iv_sqrt_pos(rat_to_iv(s_k)))
        I_iv = iv_add(I_iv, iv_mul_nonneg(rat_to_iv(c_k), inv_sqrt_s_iv))

    cb = cert.get("claimed_bounds")
    if not isinstance(cb, dict):
        fail("missing claimed_bounds")
    claimed_I_fp = cb.get("I_ub_fp")
    if isinstance(claimed_I_fp, bool) or not isinstance(claimed_I_fp, int):
        fail("bad I_ub_fp")
    claimed_I_iv = rat_to_iv(Fraction(claimed_I_fp, scale))
    if not (I_iv[1] <= claimed_I_iv[0]):
        fail("Independent I_hi exceeds claimed I_ub_fp")

    C_buser_iv = iv_div_pos(iv_mul_nonneg(I_iv, I_iv), pi_iv)
    cb_head = parse_rat(cb.get("C_buser_headline"), "C_buser_headline")
    bk_head = parse_rat(cb.get("C_20c_BK2026_headline"), "C_20c_BK2026_headline")
    kls_head = parse_rat(cb.get("C_20c_KLS14_headline"), "C_20c_KLS14_headline")
    bk_cp = parse_rat(cb.get("BK2026_CP"), "BK2026_CP")
    kls_cp = parse_rat(cb.get("KLS14_CP"), "KLS14_CP")

    if bk_cp != Fraction(25, 1):
        fail(f"BK2026_CP tampered: {bk_cp}")
    if kls_cp != Fraction(13810833, 1000000):
        fail(f"KLS14_CP tampered: {kls_cp}")

    bk_iv = iv_sqrt_pos(iv_mul_nonneg(C_buser_iv, rat_to_iv(bk_cp)))
    kls_iv = iv_sqrt_pos(iv_mul_nonneg(C_buser_iv, rat_to_iv(kls_cp)))

    if not (C_buser_iv[1] < rat_to_iv(cb_head)[0]):
        fail("C_buser headline failed")
    if not (bk_iv[1] < rat_to_iv(bk_head)[0]):
        fail("BK2026 headline failed")
    if not (kls_iv[1] < rat_to_iv(kls_head)[0]):
        fail("KLS14 headline failed")

    return {
        "status": "PASS",
        "leaves_bisected_grid_free": leaves,
        "cert_grid_intervals": len(grid) - 1,
        "worst_leaf": worst_interval,
        "min_leaf_phi_lo": format_iv((min_leaf_lo, min_leaf_lo), 12)[0],
        "tail_phi_lo": format_iv((tail_lo, tail_lo), 12)[0],
        "I_iv": format_iv(I_iv, 14),
        "C_buser_iv": format_iv(C_buser_iv, 12),
        "C_20c_BK2026_iv": format_iv(bk_iv, 12),
        "C_20c_KLS14_iv": format_iv(kls_iv, 12),
        "pi_stormer_iv": format_iv(pi_iv, 15),
    }


def main() -> None:
    cert_path = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else (Path(__file__).resolve().parent.parent / "c20c_ub" / "c20c_ub_cert.json")
    cert = json.loads(cert_path.read_text(encoding="utf-8"), parse_float=reject_float)
    res = verify_c20c_independent(cert)
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
