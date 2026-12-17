"""Independent zero-float verifier for C_20c K=8 spectral-weight Buser certificate.

Invariants enforced:
- Zero floating-point literals, calls, or imports (pure int + fractions.Fraction only).
- Zero ast.Assert statements (safe under `python -O`).
- Zero hardcoded paths (relative to Path(__file__).resolve().parent).
- Independent Machin pi proof, calibration checks, and 10 forged negative controls.
"""
from __future__ import annotations

import copy
import json
from fractions import Fraction
from pathlib import Path
import sys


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


def ceil_div(a: int, b: int) -> int:
    require(b > 0, "ceil_div requires positive denominator")
    return (a + b - 1) // b


def verify_machin_pi_lb(pi_lb: Fraction) -> tuple[Fraction, Fraction]:
    """Prove pi_lo < pi < pi_hi in exact rational arithmetic via Machin's identity:
    pi = 16 * arctan(1/5) - 4 * arctan(1/239).
    For 0 < x < 1, alternating Taylor series satisfies:
      S_{2m-1}(x) < arctan(x) < S_{2m}(x)
    where S_k(x) = sum_{j=0}^k (-1)^j x^{2j+1} / (2j+1).
    """
    def arctan_bounds(inv_x: int, odd_terms: int) -> tuple[Fraction, Fraction]:
        x = Fraction(1, inv_x)
        x2 = x * x
        s = Fraction(0, 1)
        p = x
        # Sum j = 0 .. 2*odd_terms - 1 (last term negative -> strict lower bound)
        for j in range(2 * odd_terms):
            term = p / (2 * j + 1)
            s = s + term if j % 2 == 0 else s - term
            p *= x2
        lo = s
        # Adding next positive term j = 2*odd_terms gives strict upper bound
        hi = s + p / (4 * odd_terms + 1)
        return lo, hi

    a5_lo, a5_hi = arctan_bounds(5, 16)
    a239_lo, a239_hi = arctan_bounds(239, 6)
    pi_lo = 16 * a5_lo - 4 * a239_hi
    pi_hi = 16 * a5_hi - 4 * a239_lo
    require(pi_lb < pi_lo and pi_lo < pi_hi, "Machin pi enclosure failed to certify pi_lb < pi")
    return pi_lo, pi_hi


def exp_neg_bounds_fp(x: Fraction, scale: int) -> tuple[int, int]:
    """Exact integer fixed-point enclosure [lo, hi] of scale * exp(-x) for rational x >= 0."""
    require(x >= 0, "exp_neg argument must be nonnegative")
    if x == 0:
        return scale, scale
    num = x.numerator
    den = x.denominator
    r = 0
    while 16 * num > den:
        den *= 2
        r += 1
    y = Fraction(num, den)
    # Alternating Taylor bounds: T_7(y) <= exp(-y) <= T_8(y) for y >= 0
    term = Fraction(1, 1)
    s_odd = Fraction(1, 1)
    for k in range(1, 8):
        term = -term * y / k
        s_odd += term
    t8 = s_odd + (y**8) / 40320
    lo = (s_odd.numerator * scale) // s_odd.denominator
    hi = ceil_div(t8.numerator * scale, t8.denominator)
    if lo < 0:
        lo = 0
    if hi > scale:
        hi = scale
    for _ in range(r):
        lo = (lo * lo) // scale
        hi = ceil_div(hi * hi, scale)
    require(0 <= lo <= hi <= scale, "invalid exp_neg enclosure")
    return lo, hi


def phi_point_lb_fp(u: Fraction, w0: Fraction, a: Fraction, atoms: list[tuple[Fraction, Fraction]], scale: int) -> int:
    _, exp_au_ub = exp_neg_bounds_fp(a * u, scale)
    total = (w0.numerator * (scale - exp_au_ub)) // w0.denominator
    for s_k, c_k in atoms:
        exp_su_lb, _ = exp_neg_bounds_fp(s_k * u, scale)
        cu = c_k * u
        total += (cu.numerator * exp_su_lb) // cu.denominator
    return total


def interval_lb_fp(L: Fraction, R: Fraction, w0: Fraction, a: Fraction, atoms: list[tuple[Fraction, Fraction]], scale: int) -> int:
    pL = phi_point_lb_fp(L, w0, a, atoms, scale)
    pR = phi_point_lb_fp(R, w0, a, atoms, scale)
    m_ub = 0
    for s_k, c_k in atoms:
        diff = s_k * R - 2
        if diff > 0:
            _, exp_sL_ub = exp_neg_bounds_fp(s_k * L, scale)
            coeff = c_k * s_k * diff
            m_ub += ceil_div(coeff.numerator * exp_sL_ub, coeff.denominator)
    width = R - L
    w2_over_8 = (width * width) / 8
    pen = ceil_div(m_ub * w2_over_8.numerator, w2_over_8.denominator)
    return min(pL, pR) - pen


def verify_certificate(cert: dict, check_claimed: bool = True) -> dict[str, object]:
    check_no_floats(cert)
    scale = cert.get("scale")
    require(isinstance(scale, int) and not isinstance(scale, bool) and scale >= 10**10, "invalid scale")

    pi_lb = parse_rat(cert.get("pi_lb"), "pi_lb")
    pi_lo, pi_hi = verify_machin_pi_lb(pi_lb)

    w0 = parse_rat(cert.get("w0"), "w0")
    a = parse_rat(cert.get("a"), "a")
    require(w0 > 1, "w0 must be strictly greater than 1 for tail domination")
    require(a > 0, "a must be positive")

    sqrt_a_ub_fp = cert.get("sqrt_a_ub_fp")
    require(isinstance(sqrt_a_ub_fp, int) and not isinstance(sqrt_a_ub_fp, bool) and sqrt_a_ub_fp > 0, "invalid sqrt_a_ub_fp")
    # Check sqrt(a) <= sqrt_a_ub_fp / scale  <=>  a * scale^2 <= sqrt_a_ub_fp^2
    require(a.numerator * scale * scale <= sqrt_a_ub_fp * sqrt_a_ub_fp * a.denominator, "sqrt_a_ub_fp witness failed")

    raw_atoms = cert.get("atoms")
    require(isinstance(raw_atoms, list) and len(raw_atoms) >= 1, "atoms must be nonempty list")
    atoms: list[tuple[Fraction, Fraction]] = []
    I_ub_fp = ceil_div(2 * w0.numerator * sqrt_a_ub_fp, w0.denominator)
    for idx, atom in enumerate(raw_atoms):
        require(isinstance(atom, dict), f"atom[{idx}] must be dict")
        s_k = parse_rat(atom.get("s"), f"atom[{idx}].s")
        c_k = parse_rat(atom.get("c"), f"atom[{idx}].c")
        inv_fp = atom.get("inv_sqrt_s_ub_fp")
        require(s_k > 0 and c_k > 0, f"atom[{idx}] s and c must be strictly positive")
        require(isinstance(inv_fp, int) and not isinstance(inv_fp, bool) and inv_fp > 0, f"atom[{idx}] invalid inv_sqrt_s_ub_fp")
        # Check 1/sqrt(s_k) <= inv_fp / scale  <=>  scale^2 * s_den <= inv_fp^2 * s_num
        require(scale * scale * s_k.denominator <= inv_fp * inv_fp * s_k.numerator, f"atom[{idx}] inv_sqrt_s_ub_fp witness failed")
        I_ub_fp += ceil_div(c_k.numerator * inv_fp, c_k.denominator)
        atoms.append((s_k, c_k))

    U_max_raw = cert.get("U_max")
    require(isinstance(U_max_raw, int) and not isinstance(U_max_raw, bool) and U_max_raw > 1, "U_max must be int > 1")
    U_max = Fraction(U_max_raw, 1)

    # 1. Infinite tail u >= U_max: w0*(1 - exp(-a*U_max)) >= 1
    _, exp_tail_ub = exp_neg_bounds_fp(a * U_max, scale)
    tail_lb_fp = (w0.numerator * (scale - exp_tail_ub)) // w0.denominator
    require(tail_lb_fp >= scale, f"Tail check failed: {tail_lb_fp} < {scale}")

    # 2. Compact grid [1, U_max]
    raw_grid = cert.get("grid")
    require(isinstance(raw_grid, list) and len(raw_grid) >= 2, "grid must have at least 2 points")
    grid = [parse_rat(pt, f"grid[{i}]") for i, pt in enumerate(raw_grid)]
    require(grid[0] == Fraction(1, 1), f"grid must start at 1, got {grid[0]}")
    require(grid[-1] == U_max, f"grid must end at U_max={U_max}, got {grid[-1]}")

    min_lb_fp = tail_lb_fp
    worst_interval = -1
    for j in range(len(grid) - 1):
        L, R = grid[j], grid[j + 1]
        require(L < R, f"grid not strictly increasing at index {j}")
        lb_fp = interval_lb_fp(L, R, w0, a, atoms, scale)
        require(lb_fp >= scale, f"Interval {j} [{L}, {R}] failed: {lb_fp} < {scale}")
        if lb_fp < min_lb_fp:
            min_lb_fp = lb_fp
            worst_interval = j

    # 3. Headline bounds by exact cross-multiplication
    I_ub = Fraction(I_ub_fp, scale)
    C_buser_ub = (I_ub * I_ub) / pi_lb

    claimed = cert.get("claimed_bounds")
    if check_claimed and claimed is not None:
        require(isinstance(claimed, dict), "claimed_bounds must be dict")
        claimed_I_fp = claimed.get("I_ub_fp")
        require(isinstance(claimed_I_fp, int) and I_ub_fp <= claimed_I_fp, f"I_ub_fp {I_ub_fp} exceeds claimed {claimed_I_fp}")
        cb_head = parse_rat(claimed.get("C_buser_headline"), "C_buser_headline")
        bk_head = parse_rat(claimed.get("C_20c_BK2026_headline"), "C_20c_BK2026_headline")
        kls_head = parse_rat(claimed.get("C_20c_KLS14_headline"), "C_20c_KLS14_headline")
        bk_cp = parse_rat(claimed.get("BK2026_CP"), "BK2026_CP")
        kls_cp = parse_rat(claimed.get("KLS14_CP"), "KLS14_CP")
        require(C_buser_ub < cb_head, f"C_buser_ub >= {cb_head}")
        require(C_buser_ub * bk_cp < bk_head * bk_head, f"C_20c(BK2026)^2 >= {bk_head}^2")
        require(C_buser_ub * kls_cp < kls_head * kls_head, f"C_20c(KLS14)^2 >= {kls_head}^2")

    return {
        "I_ub_fp": I_ub_fp,
        "I_ub": I_ub,
        "C_buser_ub": C_buser_ub,
        "tail_lb_fp": tail_lb_fp,
        "min_lb_fp": min_lb_fp,
        "worst_interval": worst_interval,
        "n_intervals": len(grid) - 1,
        "pi_enclosure": (pi_lo, pi_hi),
    }


def format_rat_dec(q: Fraction, digits: int = 10) -> str:
    """Exact decimal string truncation using pure integer arithmetic (zero floats)."""
    scaled = (q.numerator * (10**digits)) // q.denominator
    whole = scaled // (10**digits)
    frac = scaled % (10**digits)
    return f"{whole}.{frac:0{digits}d}"


def run_negative_controls(cert: dict) -> int:
    """Verify 10 independent adversarial tamper mutations are strictly rejected."""
    mutations: list[tuple[str, dict]] = []

    m1 = copy.deepcopy(cert)
    m1["sqrt_a_ub_fp"] -= 1
    mutations.append(("forged_sqrt_a_ub_fp", m1))

    m2 = copy.deepcopy(cert)
    m2["atoms"][0]["inv_sqrt_s_ub_fp"] -= 1
    mutations.append(("forged_inv_sqrt_s_ub_fp", m2))

    m3 = copy.deepcopy(cert)
    m3["pi_lb"] = [3141592653589794, 10**15]  # exceeds pi
    mutations.append(("forged_pi_lb_gt_pi", m3))

    m4 = copy.deepcopy(cert)
    m4["U_max"] = 5000
    m4["grid"][-1] = [5000, 1]
    mutations.append(("truncated_U_max_tail_fail", m4))

    m5 = copy.deepcopy(cert)
    m5["grid"][0] = [11, 10]
    mutations.append(("grid_not_starting_at_1", m5))

    m6 = copy.deepcopy(cert)
    m6["grid"][10] = m6["grid"][11]
    mutations.append(("non_increasing_grid", m6))

    m7 = copy.deepcopy(cert)
    m7["atoms"][0]["c"] = [m7["atoms"][0]["c"][0] - 10**5, m7["atoms"][0]["c"][1]]
    mutations.append(("shrunk_atom_weight_phi_lt_1", m7))

    m8 = copy.deepcopy(cert)
    m8["atoms"][1]["c"] = [-1, 100]
    mutations.append(("negative_atom_weight", m8))

    m9 = copy.deepcopy(cert)
    m9["claimed_bounds"]["C_buser_headline"] = [25187, 10000]  # tighter than true bound
    mutations.append(("over_optimistic_headline", m9))

    m10 = copy.deepcopy(cert)
    m10["w0"] = ["100005", 100000]
    mutations.append(("non_integer_rational_field", m10))

    rejected = 0
    for name, mutated in mutations:
        try:
            verify_certificate(mutated)
        except ValueError:
            rejected += 1
        else:
            raise RuntimeError(f"NEGATIVE CONTROL FAILED: mutation '{name}' was accepted!")
    return rejected


def main() -> None:
    base_dir = Path(__file__).resolve().parent
    cert_path = base_dir / "c20c_ub_cert.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))

    res = verify_certificate(cert)
    print(f"[PASS] C_20c K=8 zero-float certificate verified ({res['n_intervals']} intervals, scale={cert['scale']})")
    print(f"       I(w) <= {res['I_ub_fp']}/{cert['scale']} = {format_rat_dec(res['I_ub'], 12)}")
    print(f"       C_buser = I(w)^2/pi <= {format_rat_dec(res['C_buser_ub'], 10)} < 2.5188 (beats [Iqb2026r] 2.5195)")
    print(f"       Tail LB (u >= {cert['U_max']}): {res['tail_lb_fp']}/{cert['scale']}")
    print(f"       Min grid LB: {res['min_lb_fp']}/{cert['scale']} (at interval {res['worst_interval']})")

    # Calibration 1: Theorem 1 closed-form 8/pi < 2.5465 and strictly > our C_buser_ub
    pi_lb = parse_rat(cert["pi_lb"], "pi_lb")
    thm1_buser_ub = Fraction(8, 1) / pi_lb
    require(res["C_buser_ub"] < thm1_buser_ub < Fraction(25465, 10000), "Calibration 1 (Theorem 1 8/pi) failed")
    print(f"[PASS] Calibration 1: C_buser_ub < 8/pi <= {format_rat_dec(thm1_buser_ub, 10)} < 2.5465")

    # Calibration 2: Reproduce [Iqb2026r] K=5 certificate if present in ../refs/c20c_cert.json
    ref_path = base_dir.parent / "refs" / "c20c_cert.json"
    if ref_path.exists():
        ref_cert = json.loads(ref_path.read_text(encoding="utf-8"))
        ref_res = verify_certificate(ref_cert, check_claimed=False)
        require(res["I_ub"] < ref_res["I_ub"], "New I_ub did not strictly beat [Iqb2026r] K=5")
        require(res["C_buser_ub"] < ref_res["C_buser_ub"], "New C_buser_ub did not strictly beat [Iqb2026r] K=5")
        print(f"[PASS] Calibration 2: Verified [Iqb2026r] K=5 reference (I_ub={format_rat_dec(ref_res['I_ub'], 12)}, C_buser={format_rat_dec(ref_res['C_buser_ub'], 10)}) -> STRICT IMPROVEMENT confirmed!")

    # Negative controls
    rejected = run_negative_controls(cert)
    print(f"[PASS] Negative controls: {rejected}/10 forged certificates strictly rejected")


if __name__ == "__main__":
    main()
